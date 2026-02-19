package main

import (
    "fmt"
    "html/template"
    "io"
    "log"
    "net"
    "net/http"
    "os"
    "path/filepath"
    "strings"
)

const QR_SIZE = 37


func EncodeV3MRSBits(payload []byte, out *[560]bool) error {
	if len(payload) > 44 {
		return fmt.Errorf("payload too long for QR V3-M byte mode: %d > 44", len(payload))
	}

	// 70 codewords (stack-allocated)
	var cw [70]byte

	if err := buildV3MDataCodewords(&cw, payload); err != nil {
		return err
	}
	rsECC26(&cw)

	// Write bits MSB-first per codeword
	o := 0
	for i := 0; i < 70; i++ {
		b := cw[i]
		out[o+0] = (b & 0x80) != 0
		out[o+1] = (b & 0x40) != 0
		out[o+2] = (b & 0x20) != 0
		out[o+3] = (b & 0x10) != 0
		out[o+4] = (b & 0x08) != 0
		out[o+5] = (b & 0x04) != 0
		out[o+6] = (b & 0x02) != 0
		out[o+7] = (b & 0x01) != 0
		o += 8
	}

	return nil
}

func DecodeV3MRSBits(in *[560]bool) ([]byte, error) {
    var cw [70]byte
    o := 0
    for i := 0; i < 70; i++ {
        var b byte
        if in[o+0] {
            b |= 0x80
        }
        if in[o+1] {
            b |= 0x40
        }
        if in[o+2] {
            b |= 0x20
        }
        if in[o+3] {
            b |= 0x10
        }
        if in[o+4] {
            b |= 0x08
        }
        if in[o+5] {
            b |= 0x04
        }
        if in[o+6] {
            b |= 0x02
        }
        if in[o+7] {
            b |= 0x01
        }
        cw[i] = b
        o += 8
    }

    var chk [70]byte
    copy(chk[:44], cw[:44])
    rsECC26(&chk)
    for i := 44; i < 70; i++ {
        if cw[i] != chk[i] {
            return nil, fmt.Errorf("ecc mismatch at codeword %d", i)
        }
    }

    byteIdx := 0
    bitPos := uint(7)
    readBit := func() (uint, error) {
        if byteIdx >= 44 {
            return 0, fmt.Errorf("unexpected end of data codewords")
        }
        v := (cw[byteIdx] >> bitPos) & 1
        if bitPos == 0 {
            bitPos = 7
            byteIdx++
        } else {
            bitPos--
        }
        return uint(v), nil
    }
    readBits := func(n uint) (uint, error) {
        v := uint(0)
        for i := uint(0); i < n; i++ {
            bit, err := readBit()
            if err != nil {
                return 0, err
            }
            v = (v << 1) | bit
        }
        return v, nil
    }

    mode, err := readBits(4)
    if err != nil {
        return nil, err
    }
    if mode != 0b0100 {
        return nil, fmt.Errorf("unsupported mode: %04b", mode)
    }

    count, err := readBits(8)
    if err != nil {
        return nil, err
    }
    if count > 44 {
        return nil, fmt.Errorf("invalid payload length: %d", count)
    }

    payload := make([]byte, int(count))
    for i := 0; i < int(count); i++ {
        v, err := readBits(8)
        if err != nil {
            return nil, err
        }
        payload[i] = byte(v)
    }
    return payload, nil
}

// -------------------- Data codewords (V3-M byte mode) --------------------

func buildV3MDataCodewords(out *[70]byte, payload []byte) error {
	// Writes out[0..43] (44 data codewords).

	var (
		byteIdx = 0
		bitPos  = uint(7)
	)

	putBit := func(v bool) {
		if v {
			out[byteIdx] |= (1 << bitPos)
		}
		if bitPos == 0 {
			bitPos = 7
			byteIdx++
		} else {
			bitPos--
		}
	}

	putBits := func(val uint, n uint) {
		for i := int(n) - 1; i >= 0; i-- {
			putBit(((val >> uint(i)) & 1) == 1)
		}
	}

	// Mode 0100
	putBits(0b0100, 4)

	// Count (8 bits)
	if len(payload) > 255 {
		return fmt.Errorf("payload too long for byte-mode count field: %d > 255", len(payload))
	}
	putBits(uint(len(payload)), 8)

	// Data bytes
	for _, b := range payload {
		putBits(uint(b), 8)
	}

	// Terminator up to 4 zeros
	usedBits := byteIdx*8 + int(7-bitPos)
	remaining := 44*8 - usedBits
	if remaining < 0 {
		return fmt.Errorf("payload does not fit in V3-M data capacity")
	}
	term := 4
	if remaining < term {
		term = remaining
	}
	for i := 0; i < term; i++ {
		putBit(false)
	}

	// Pad to byte boundary
	for bitPos != 7 {
		putBit(false)
	}

	// Pad bytes to 44 codewords
	pads := [2]byte{0xEC, 0x11}
	p := 0
	for byteIdx < 44 {
		out[byteIdx] = pads[p]
		p ^= 1
		byteIdx++
	}
	return nil
}

// -------------------- Reed–Solomon ECC (GF(256), prim 0x11D), nsym=26 --------------------

const prim = 0x11D

var (
	gfExp [512]byte
	gfLog [256]byte
	gen26 [27]byte
)

func init() {
	// Build GF(256) exp/log tables (generator 2).
	x := 1
	for i := 0; i < 255; i++ {
		gfExp[i] = byte(x)
		gfLog[byte(x)] = byte(i)
		x <<= 1
		if x&0x100 != 0 {
			x ^= prim
		}
	}
	for i := 255; i < 512; i++ {
		gfExp[i] = gfExp[i-255]
	}

	// Precompute generator polynomial for nsym=26 (roots alpha^0..alpha^25).
	var gen [27]byte
	gen[0] = 1
	genLen := 1

	for i := 0; i < 26; i++ {
		r := gfPow(2, i)

		var tmp [27]byte
		for j := 0; j < genLen; j++ {
			tmp[j] ^= gen[j]
			tmp[j+1] ^= gfMul(gen[j], r)
		}
		genLen++
		for j := 0; j < genLen; j++ {
			gen[j] = tmp[j]
		}
	}
	gen26 = gen
}

func gfMul(a, b byte) byte {
	if a == 0 || b == 0 {
		return 0
	}
	return gfExp[int(gfLog[a])+int(gfLog[b])]
}

func gfPow(a byte, p int) byte {
	if p == 0 {
		return 1
	}
	if a == 0 {
		return 0
	}
	return gfExp[(int(gfLog[a])*p)%255]
}

func rsECC26(cw *[70]byte) {
	var parity [26]byte

	for i := 0; i < 44; i++ {
		feedback := cw[i] ^ parity[0]

		copy(parity[0:], parity[1:])
		parity[25] = 0

		if feedback != 0 {
			for j := 0; j < 26; j++ {
				parity[j] ^= gfMul(gen26[j+1], feedback)
			}
		}
	}

	for i := 0; i < 26; i++ {
		cw[44+i] = parity[i]
	}
}


type QRCode struct  {
  Data [QR_SIZE][QR_SIZE]bool
}


func drawSquare(x int, y int, width int, height int, val bool, qr *QRCode) {
  for i := range width {
    for j := range height {
      qr.Data[y + j][x + i] = val
    }
  }
}

func drawFinder(x int, y int, qr *QRCode) {
  drawSquare(x, y, 9, 9, true, qr)
  drawSquare(x+1, y+1, 7, 7, false, qr)
  drawSquare(x+2, y+2, 5, 5, true, qr)
  drawSquare(x+3, y+3, 3, 3, false, qr)
}

func drawTiming(x int, y int, stopX int, stopY int, qr *QRCode) {
  i := x
  j := y

  dx := 0
  if stopX < x {
    dx = -1
  }
  if stopX > x {
    dx = 1
  }

  dy := 0
  if stopY < y {
    dy = -1
  }
  if stopY > y {
    dy = 1
  }


  color := false
  for i <= stopX && j <= stopY {
    qr.Data[j][i] = color
    color = !color
    i += dx
    j += dy
  }
}

func drawLine(x int, y int, stopX int, stopY int, color bool, qr *QRCode) {
  i := x
  j := y

  dx := 0
  if stopX < x {
    dx = -1
  }
  if stopX > x {
    dx = 1
  }

  dy := 0
  if stopY < y {
    dy = -1
  }
  if stopY > y {
    dy = 1
  }


  for i <= stopX && j <= stopY {
    qr.Data[j][i] = color
    i += dx
    j += dy
  }
}



func buildQR(data []byte, res *QRCode) {
  // Note: inefficient but good enough for now
  var reservedMask QRCode
 
  // border
  drawSquare(0, 0, QR_SIZE, QR_SIZE, true, res)
  drawSquare(4, 4, QR_SIZE - 8, QR_SIZE - 8, false, res)

  drawSquare(0, 0, QR_SIZE, QR_SIZE, true, &reservedMask)
  drawSquare(4, 4, QR_SIZE - 8, QR_SIZE - 8, false, &reservedMask)

  // finder pattern w/ outline
  drawFinder(3,3, res)
  drawFinder(QR_SIZE - 3 - 9, 3, res)
  drawFinder(3, QR_SIZE - 3 - 9, res)

  drawSquare(3, 3, 9, 9, true, &reservedMask)
  drawSquare(QR_SIZE - 3 - 9, 3, 9, 9, true, &reservedMask)
  drawSquare(3, QR_SIZE - 3 - 9, 9, 9, true, &reservedMask)

  // alignment pattern
  drawSquare(24, 24, 5, 5, false, res)
  drawSquare(25, 25, 3, 3, true, res)
  res.Data[26][26] = false

  drawSquare(24, 24, 5, 5, true, &reservedMask)

  // draw timing patterns
  drawTiming(10, 12, 10, 24, res)
  drawTiming(12, 10, 24, 10, res)

  drawLine(10, 12, 10, 24, true, &reservedMask)
  drawLine(12, 10, 24, 10, true, &reservedMask)

  // dark spot
  res.Data[25][12] = false
  reservedMask.Data[25][12] = true

  // format information reserve (both copies; skip timing modules by coordinate choice)
  tlx := [15]int{12, 12, 12, 12, 12, 12, 12, 12, 11, 9, 8, 7, 6, 5, 4}
  tly := [15]int{4, 5, 6, 7, 8, 9, 11, 12, 12, 12, 12, 12, 12, 12, 12}
  trx := [15]int{32, 31, 30, 29, 28, 27, 26, 25, 12, 12, 12, 12, 12, 12, 12}
  try := [15]int{12, 12, 12, 12, 12, 12, 12, 12, 26, 27, 28, 29, 30, 31, 32}
  for i := 0; i < 15; i++ {
    reservedMask.Data[tly[i]][tlx[i]] = true
    reservedMask.Data[try[i]][trx[i]] = true
  }

  var bits [560]bool
  err := EncodeV3MRSBits(data, &bits)
  if err != nil {
    panic(err)
  }

  bitIndex := 0
  up := true
  for rightX := QR_SIZE - 5; rightX >= 5; rightX -= 2 {
    if rightX == 10 {
      rightX = 9
    }
    if up {
      for y := QR_SIZE - 5; y >= 4; y-- {
        x := rightX
        if !reservedMask.Data[y][x] && bitIndex < 560 {
          res.Data[y][x] = !bits[bitIndex]
          bitIndex++
        }
        x = rightX - 1
        if !reservedMask.Data[y][x] && bitIndex < 560 {
          res.Data[y][x] = !bits[bitIndex]
          bitIndex++
        }
      }
    } else {
      for y := 4; y <= QR_SIZE - 5; y++ {
        x := rightX
        if !reservedMask.Data[y][x] && bitIndex < 560 {
          res.Data[y][x] = !bits[bitIndex]
          bitIndex++
        }
        x = rightX - 1
        if !reservedMask.Data[y][x] && bitIndex < 560 {
          res.Data[y][x] = !bits[bitIndex]
          bitIndex++
        }
      }
    }
    up = !up
  }

  var masked [8]QRCode
  bestMask := 0
  bestScore := int(^uint(0) >> 1)
  for mask := 0; mask < 8; mask++ {
    masked[mask] = *res
    for y := 4; y <= QR_SIZE-5; y++ {
      for x := 4; x <= QR_SIZE-5; x++ {
        if reservedMask.Data[y][x] {
          continue
        }

        ry := y - 4
        rx := x - 4
        apply := false
        switch mask {
        case 0:
          apply = ((ry + rx) % 2) == 0
        case 1:
          apply = (ry % 2) == 0
        case 2:
          apply = (rx % 3) == 0
        case 3:
          apply = ((ry + rx) % 3) == 0
        case 4:
          apply = (((ry / 2) + (rx / 3)) % 2) == 0
        case 5:
          apply = (((ry * rx) % 2) + ((ry * rx) % 3)) == 0
        case 6:
          apply = ((((ry * rx) % 2) + ((ry * rx) % 3)) % 2) == 0
        case 7:
          apply = ((((ry + rx) % 2) + ((ry * rx) % 3)) % 2) == 0
        }

        if apply {
          masked[mask].Data[y][x] = !masked[mask].Data[y][x]
        }
      }
    }

    // BEGIN write_format_info
    // ECL=M => 00, plus 3 mask bits.
    formatData := mask
    rem := formatData << 10
    for i := 14; i >= 10; i-- {
      if ((rem >> i) & 1) != 0 {
        rem ^= 0x537 << (i - 10)
      }
    }
    formatBits := ((formatData << 10) | rem) ^ 0x5412

    // Top-left copy (skip timing at (12,10) and (10,12)).
    tlx := [15]int{12, 12, 12, 12, 12, 12, 12, 12, 11, 9, 8, 7, 6, 5, 4}
    tly := [15]int{4, 5, 6, 7, 8, 9, 11, 12, 12, 12, 12, 12, 12, 12, 12}
    // Top-right row + bottom-left column copy.
    trx := [15]int{32, 31, 30, 29, 28, 27, 26, 25, 12, 12, 12, 12, 12, 12, 12}
    try := [15]int{12, 12, 12, 12, 12, 12, 12, 12, 26, 27, 28, 29, 30, 31, 32}
    for i := 0; i < 15; i++ {
      bit := ((formatBits >> i) & 1) != 0
      masked[mask].Data[tly[i]][tlx[i]] = !bit
      masked[mask].Data[try[i]][trx[i]] = !bit
    }
    // END write_format_info

    // BEGIN score_mask
    score := 0

    // Penalty 1: long runs in rows.
    for y := 4; y <= QR_SIZE-5; y++ {
      runColor := masked[mask].Data[y][4]
      runLen := 1
      for x := 5; x <= QR_SIZE-5; x++ {
        color := masked[mask].Data[y][x]
        if color == runColor {
          runLen++
        } else {
          if runLen >= 5 {
            score += 3 + (runLen - 5)
          }
          runColor = color
          runLen = 1
        }
      }
      if runLen >= 5 {
        score += 3 + (runLen - 5)
      }
    }

    // Penalty 1: long runs in columns.
    for x := 4; x <= QR_SIZE-5; x++ {
      runColor := masked[mask].Data[4][x]
      runLen := 1
      for y := 5; y <= QR_SIZE-5; y++ {
        color := masked[mask].Data[y][x]
        if color == runColor {
          runLen++
        } else {
          if runLen >= 5 {
            score += 3 + (runLen - 5)
          }
          runColor = color
          runLen = 1
        }
      }
      if runLen >= 5 {
        score += 3 + (runLen - 5)
      }
    }

    // Penalty 2: 2x2 blocks.
    for y := 4; y < QR_SIZE-5; y++ {
      for x := 4; x < QR_SIZE-5; x++ {
        c := masked[mask].Data[y][x]
        if masked[mask].Data[y][x+1] == c && masked[mask].Data[y+1][x] == c && masked[mask].Data[y+1][x+1] == c {
          score += 3
        }
      }
    }

    // Penalty 3: finder-like pattern in rows (11-long windows).
    for y := 4; y <= QR_SIZE-5; y++ {
      for x := 4; x <= QR_SIZE-15; x++ {
        b0 := masked[mask].Data[y][x+0]
        b1 := masked[mask].Data[y][x+1]
        b2 := masked[mask].Data[y][x+2]
        b3 := masked[mask].Data[y][x+3]
        b4 := masked[mask].Data[y][x+4]
        b5 := masked[mask].Data[y][x+5]
        b6 := masked[mask].Data[y][x+6]
        b7 := masked[mask].Data[y][x+7]
        b8 := masked[mask].Data[y][x+8]
        b9 := masked[mask].Data[y][x+9]
        b10 := masked[mask].Data[y][x+10]
        if (b0 && !b1 && b2 && b3 && b4 && !b5 && b6 && !b7 && !b8 && !b9 && !b10) ||
          (!b0 && !b1 && !b2 && !b3 && b4 && !b5 && b6 && b7 && b8 && !b9 && b10) {
          score += 40
        }
      }
    }

    // Penalty 3: finder-like pattern in columns (11-long windows).
    for x := 4; x <= QR_SIZE-5; x++ {
      for y := 4; y <= QR_SIZE-15; y++ {
        b0 := masked[mask].Data[y+0][x]
        b1 := masked[mask].Data[y+1][x]
        b2 := masked[mask].Data[y+2][x]
        b3 := masked[mask].Data[y+3][x]
        b4 := masked[mask].Data[y+4][x]
        b5 := masked[mask].Data[y+5][x]
        b6 := masked[mask].Data[y+6][x]
        b7 := masked[mask].Data[y+7][x]
        b8 := masked[mask].Data[y+8][x]
        b9 := masked[mask].Data[y+9][x]
        b10 := masked[mask].Data[y+10][x]
        if (b0 && !b1 && b2 && b3 && b4 && !b5 && b6 && !b7 && !b8 && !b9 && !b10) ||
          (!b0 && !b1 && !b2 && !b3 && b4 && !b5 && b6 && b7 && b8 && !b9 && b10) {
          score += 40
        }
      }
    }

    // Penalty 4: dark/light balance.
    darkCount := 0
    total := 29 * 29
    for y := 4; y <= QR_SIZE-5; y++ {
      for x := 4; x <= QR_SIZE-5; x++ {
        if masked[mask].Data[y][x] {
          darkCount++
        }
      }
    }
    percent := (darkCount * 100) / total
    diff := percent - 50
    if diff < 0 {
      diff = -diff
    }
    score += (diff / 5) * 10

    if score < bestScore {
      bestScore = score
      bestMask = mask
    }
    // END score_mask
  }

  _ = bestScore
  *res = masked[bestMask]
}

func ExtractPayloadFromQRCode(qr *QRCode) ([]byte, error) {
  // Rebuild reserved function modules.
  var reservedMask QRCode
  drawSquare(0, 0, QR_SIZE, QR_SIZE, true, &reservedMask)
  drawSquare(4, 4, QR_SIZE - 8, QR_SIZE - 8, false, &reservedMask)
  drawSquare(3, 3, 9, 9, true, &reservedMask)
  drawSquare(QR_SIZE - 3 - 9, 3, 9, 9, true, &reservedMask)
  drawSquare(3, QR_SIZE - 3 - 9, 9, 9, true, &reservedMask)
  drawSquare(24, 24, 5, 5, true, &reservedMask)
  drawLine(10, 12, 10, 24, true, &reservedMask)
  drawLine(12, 10, 24, 10, true, &reservedMask)
  reservedMask.Data[25][12] = true

  tlx := [15]int{12, 12, 12, 12, 12, 12, 12, 12, 11, 9, 8, 7, 6, 5, 4}
  tly := [15]int{4, 5, 6, 7, 8, 9, 11, 12, 12, 12, 12, 12, 12, 12, 12}
  trx := [15]int{32, 31, 30, 29, 28, 27, 26, 25, 12, 12, 12, 12, 12, 12, 12}
  try := [15]int{12, 12, 12, 12, 12, 12, 12, 12, 26, 27, 28, 29, 30, 31, 32}
  for i := 0; i < 15; i++ {
    reservedMask.Data[tly[i]][tlx[i]] = true
    reservedMask.Data[try[i]][trx[i]] = true
  }

  formatA := 0
  formatB := 0
  for i := 0; i < 15; i++ {
    if !qr.Data[tly[i]][tlx[i]] {
      formatA |= 1 << i
    }
    if !qr.Data[try[i]][trx[i]] {
      formatB |= 1 << i
    }
  }

  format := formatA
  if format != formatB {
    return nil, fmt.Errorf("format copy mismatch: %015b != %015b", formatA, formatB)
  }
  unmaskedFormat := format ^ 0x5412

  rem := unmaskedFormat
  for i := 14; i >= 10; i-- {
    if ((rem >> i) & 1) != 0 {
      rem ^= 0x537 << (i - 10)
    }
  }
  if rem != 0 {
    return nil, fmt.Errorf("format BCH check failed")
  }

  mask := (unmaskedFormat >> 10) & 0x7
  if mask < 0 || mask > 7 {
    return nil, fmt.Errorf("invalid mask id: %d", mask)
  }

  var bits [560]bool
  bitIndex := 0
  up := true
  for rightX := QR_SIZE - 5; rightX >= 5; rightX -= 2 {
    if rightX == 10 {
      rightX = 9
    }
    if up {
      for y := QR_SIZE - 5; y >= 4; y-- {
        x := rightX
        if !reservedMask.Data[y][x] && bitIndex < 560 {
          v := qr.Data[y][x]
          ry := y - 4
          rx := x - 4
          apply := false
          switch mask {
          case 0:
            apply = ((ry + rx) % 2) == 0
          case 1:
            apply = (ry % 2) == 0
          case 2:
            apply = (rx % 3) == 0
          case 3:
            apply = ((ry + rx) % 3) == 0
          case 4:
            apply = (((ry / 2) + (rx / 3)) % 2) == 0
          case 5:
            apply = (((ry * rx) % 2) + ((ry * rx) % 3)) == 0
          case 6:
            apply = ((((ry * rx) % 2) + ((ry * rx) % 3)) % 2) == 0
          case 7:
            apply = ((((ry + rx) % 2) + ((ry * rx) % 3)) % 2) == 0
          }
          if apply {
            v = !v
          }
          bits[bitIndex] = !v
          bitIndex++
        }
        x = rightX - 1
        if !reservedMask.Data[y][x] && bitIndex < 560 {
          v := qr.Data[y][x]
          ry := y - 4
          rx := x - 4
          apply := false
          switch mask {
          case 0:
            apply = ((ry + rx) % 2) == 0
          case 1:
            apply = (ry % 2) == 0
          case 2:
            apply = (rx % 3) == 0
          case 3:
            apply = ((ry + rx) % 3) == 0
          case 4:
            apply = (((ry / 2) + (rx / 3)) % 2) == 0
          case 5:
            apply = (((ry * rx) % 2) + ((ry * rx) % 3)) == 0
          case 6:
            apply = ((((ry * rx) % 2) + ((ry * rx) % 3)) % 2) == 0
          case 7:
            apply = ((((ry + rx) % 2) + ((ry * rx) % 3)) % 2) == 0
          }
          if apply {
            v = !v
          }
          bits[bitIndex] = !v
          bitIndex++
        }
      }
    } else {
      for y := 4; y <= QR_SIZE - 5; y++ {
        x := rightX
        if !reservedMask.Data[y][x] && bitIndex < 560 {
          v := qr.Data[y][x]
          ry := y - 4
          rx := x - 4
          apply := false
          switch mask {
          case 0:
            apply = ((ry + rx) % 2) == 0
          case 1:
            apply = (ry % 2) == 0
          case 2:
            apply = (rx % 3) == 0
          case 3:
            apply = ((ry + rx) % 3) == 0
          case 4:
            apply = (((ry / 2) + (rx / 3)) % 2) == 0
          case 5:
            apply = (((ry * rx) % 2) + ((ry * rx) % 3)) == 0
          case 6:
            apply = ((((ry * rx) % 2) + ((ry * rx) % 3)) % 2) == 0
          case 7:
            apply = ((((ry + rx) % 2) + ((ry * rx) % 3)) % 2) == 0
          }
          if apply {
            v = !v
          }
          bits[bitIndex] = !v
          bitIndex++
        }
        x = rightX - 1
        if !reservedMask.Data[y][x] && bitIndex < 560 {
          v := qr.Data[y][x]
          ry := y - 4
          rx := x - 4
          apply := false
          switch mask {
          case 0:
            apply = ((ry + rx) % 2) == 0
          case 1:
            apply = (ry % 2) == 0
          case 2:
            apply = (rx % 3) == 0
          case 3:
            apply = ((ry + rx) % 3) == 0
          case 4:
            apply = (((ry / 2) + (rx / 3)) % 2) == 0
          case 5:
            apply = (((ry * rx) % 2) + ((ry * rx) % 3)) == 0
          case 6:
            apply = ((((ry * rx) % 2) + ((ry * rx) % 3)) % 2) == 0
          case 7:
            apply = ((((ry + rx) % 2) + ((ry * rx) % 3)) % 2) == 0
          }
          if apply {
            v = !v
          }
          bits[bitIndex] = !v
          bitIndex++
        }
      }
    }
    up = !up
  }

  if bitIndex != 560 {
    return nil, fmt.Errorf("extracted bit count mismatch: %d", bitIndex)
  }
  return DecodeV3MRSBits(&bits)
}

func printQR(qr *QRCode) {
  outRows := (QR_SIZE + 1) / 2
  buf := make([]rune, (QR_SIZE+1)*outRows)
  o := 0
  for y := 0; y < QR_SIZE; y += 2 {
    for x := 0; x < QR_SIZE; x++ {
      top := qr.Data[y][x]
      bottom := true
      if y+1 < QR_SIZE {
        bottom = qr.Data[y+1][x]
      }

      if top && bottom {
        buf[o] = '█'
      } else if top {
        buf[o] = '▀'
      } else if bottom {
        buf[o] = '▄'
      } else {
        buf[o] = ' '
      }
      o++
    }
    buf[o] = '\n'
    o++
  }

  fmt.Printf("%s", string(buf))
}



func main() {
    t := template.Must(template.ParseFiles("templates/index.html"))

    err := os.MkdirAll("uploads", 0o755)
    if err != nil {
        log.Fatalf("create uploads dir: %v", err)
    }

    http.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
        if r.URL.Path != "/" {
            http.NotFound(w, r)
            return
        }
        if r.Method != http.MethodGet {
            http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
            return
        }
        err := t.Execute(w, struct{ Message string }{})
        if err != nil {
            http.Error(w, "template error", http.StatusInternalServerError)
        }
    })

    http.HandleFunc("/upload", func(w http.ResponseWriter, r *http.Request) {
        if r.Method != http.MethodPost {
            http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
            return
        }

        err := r.ParseMultipartForm(32 << 20)
        if err != nil {
            http.Error(w, "bad multipart form", http.StatusBadRequest)
            return
        }

        files := r.MultipartForm.File["files"]
        if len(files) == 0 {
            err = t.Execute(w, struct{ Message string }{Message: "No files selected."})
            if err != nil {
                http.Error(w, "template error", http.StatusInternalServerError)
            }
            return
        }

        var b strings.Builder
        saved := 0
        for i := 0; i < len(files); i++ {
            src, err := files[i].Open()
            if err != nil {
                continue
            }

            name := filepath.Base(files[i].Filename)
            dst, err := os.Create(filepath.Join("uploads", name))
            if err != nil {
                src.Close()
                continue
            }

            _, err = io.Copy(dst, src)
            src.Close()
            dst.Close()
            if err != nil {
                continue
            }

            if b.Len() > 0 {
                b.WriteByte('\n')
            }
            b.WriteString(name)
            saved++
        }

        msg := fmt.Sprintf("Saved %d file(s):\n%s", saved, b.String())
        if saved == 0 {
            msg = "Upload failed for all files."
        }

        err = t.Execute(w, struct{ Message string }{Message: msg})
        if err != nil {
            http.Error(w, "template error", http.StatusInternalServerError)
        }
    })

    localAddr := ""
    found192 := false
    // BEGIN find_local_ipv4_addrs
    interfaces, _ := net.Interfaces()
    for i := 0; i < len(interfaces); i++ {
        if interfaces[i].Flags&net.FlagUp == 0 || interfaces[i].Flags&net.FlagLoopback != 0 {
            continue
        }
        addrs, err := interfaces[i].Addrs()
        if err != nil {
            continue
        }
        for j := 0; j < len(addrs); j++ {
            ipNet, ok := addrs[j].(*net.IPNet)
            if !ok || ipNet.IP == nil || ipNet.IP.IsLoopback() {
                continue
            }
            ip := ipNet.IP.To4()
            if ip == nil {
                continue
            }
            ipStr := ip.String()
            if strings.HasPrefix(ipStr, "192.") {
                localAddr = ipStr
                found192 = true
                break
            }
            if localAddr == "" {
                localAddr = ipStr
            }
        }
        if found192 {
            break
        }
    }
    // END find_local_ipv4_addrs

    port := os.Getenv("PORT")
    if port == "" {
        // BEGIN load_port_from_dotenv
        envData, err := os.ReadFile(".env")
        if err == nil {
            lines := strings.Split(string(envData), "\n")
            for i := 0; i < len(lines); i++ {
                line := strings.TrimSpace(lines[i])
                if line == "" || line[0] == '#' {
                    continue
                }
                if strings.HasPrefix(line, "export ") {
                    line = strings.TrimSpace(line[7:])
                }
                eq := strings.IndexByte(line, '=')
                if eq < 0 {
                    continue
                }
                key := strings.TrimSpace(line[:eq])
                if key != "PORT" {
                    continue
                }
                value := strings.TrimSpace(line[eq+1:])
                if len(value) >= 2 && ((value[0] == '"' && value[len(value)-1] == '"') || (value[0] == '\'' && value[len(value)-1] == '\'')) {
                    value = value[1 : len(value)-1]
                }
                if value != "" {
                    port = value
                    break
                }
            }
        }
        // END load_port_from_dotenv
    }
    if port == "" {
        port = "8080"
    }
    listenAddr := "0.0.0.0:" + port

    if localAddr != "" {
        log.Printf("local network URL: http://%s:%s", localAddr, port)
    } else {
        log.Println("local network URL: unavailable (no non-loopback IPv4 addresses found)")
    }
    log.Printf("firewall check: ensure inbound TCP port %s is allowed", port)
    log.Printf("example ufw rule: sudo ufw allow from 192.168.2.0/24 to any port %s proto tcp", port)


    var qr QRCode
    qrPayload := "http://localhost:" + port
    if localAddr != "" {
        qrPayload = "http://" + localAddr + ":" + port
    }
    log.Printf("printing QR for: %s", qrPayload)
    buildQR([]byte(qrPayload), &qr)
    printQR(&qr);

    log.Printf("listening on http://localhost:%s", port)
    log.Fatal(http.ListenAndServe(listenAddr, nil))
}
