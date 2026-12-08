package main

import (
	"strconv"
	"unicode"
	"unicode/utf16"
	"unicode/utf8"
)

const hexDigits = "0123456789abcdef"

func filterJsonLogs(input []byte, starts []int32, ends []int32, numLines int32, minMs int32, out []byte) int32 {
	if numLines <= 0 {
		return 0
	}
	nLines := int(numLines)
	if nLines > len(starts) {
		nLines = len(starts)
	}
	if nLines > len(ends) {
		nLines = len(ends)
	}

	outCap := len(out)
	buf := out[:0:outCap]

	for i := 0; i < nLines; i++ {
		s := int(starts[i])
		e := int(ends[i])
		if s < 0 || e < s || e > len(input) {
			continue
		}

		lvl, svc, ms, ok := parseLogLine(input[s:e], minMs)
		if !ok {
			continue
		}

		svcLen := len(svc)
		if svcLen > 4096 || outCap-len(buf) < 64+6*svcLen {
			return int32(len(buf))
		}

		buf = append(buf, `{"svc":"`...)
		buf = appendEscapedJSONString(buf, svc)
		buf = append(buf, `","ms":`...)
		buf = strconv.AppendInt(buf, int64(ms), 10)
		buf = append(buf, `,"lvl":`...)
		buf = strconv.AppendInt(buf, int64(lvl), 10)
		buf = append(buf, '}', '\n')
	}

	return int32(len(buf))
}

func isWS(b byte) bool {
	return b == ' ' || b == '\t' || b == '\n' || b == '\r'
}

func parseLogLine(line []byte, minMs int32) (lvl int32, svc []byte, ms int32, ok bool) {
	n := len(line)
	pos := 0
	for pos < n && isWS(line[pos]) {
		pos++
	}
	if pos >= n || line[pos] != '{' {
		return 0, nil, 0, false
	}
	pos++

	var found uint8 // bit 0: lvl, bit 1: svc, bit 2: ms

	for {
		for pos < n && isWS(line[pos]) {
			pos++
		}
		if pos >= n {
			return 0, nil, 0, false
		}
		if line[pos] == '}' {
			break
		}
		if line[pos] != '"' {
			return 0, nil, 0, false
		}

		keyStart, keyEnd, nextPos, keyEsc, keyOK := scanJSONString(line, pos)
		if !keyOK {
			return 0, nil, 0, false
		}
		pos = nextPos

		for pos < n && isWS(line[pos]) {
			pos++
		}
		if pos >= n || line[pos] != ':' {
			return 0, nil, 0, false
		}
		pos++

		for pos < n && isWS(line[pos]) {
			pos++
		}
		if pos >= n {
			return 0, nil, 0, false
		}

		var key []byte
		if !keyEsc {
			key = line[keyStart:keyEnd]
		} else {
			var keyBuf [32]byte
			var uok bool
			key, uok = unescapeJSONString(line[keyStart:keyEnd], keyBuf[:0])
			if !uok {
				return 0, nil, 0, false
			}
		}

		const (
			fieldOther = iota
			fieldLvl
			fieldSvc
			fieldMs
		)
		field := fieldOther
		switch len(key) {
		case 2:
			if key[0] == 'm' && key[1] == 's' {
				field = fieldMs
			}
		case 3:
			if key[0] == 'l' && key[1] == 'v' && key[2] == 'l' {
				field = fieldLvl
			} else if key[0] == 's' && key[1] == 'v' && key[2] == 'c' {
				field = fieldSvc
			}
		}

		switch field {
		case fieldLvl:
			v, np, vok := parseInt32(line, pos)
			if !vok {
				return 0, nil, 0, false
			}
			pos = np
			lvl = v
			found |= 1
		case fieldSvc:
			if line[pos] != '"' {
				return 0, nil, 0, false
			}
			vs, ve, np, vEsc, vok := scanJSONString(line, pos)
			if !vok {
				return 0, nil, 0, false
			}
			pos = np
			if !vEsc {
				svc = line[vs:ve]
			} else {
				var uok bool
				svc, uok = unescapeJSONString(line[vs:ve], make([]byte, 0, ve-vs))
				if !uok {
					return 0, nil, 0, false
				}
			}
			found |= 2
		case fieldMs:
			v, np, vok := parseInt32(line, pos)
			if !vok {
				return 0, nil, 0, false
			}
			pos = np
			ms = v
			found |= 4
		default:
			np, vok := skipJSONValue(line, pos, 0)
			if !vok {
				return 0, nil, 0, false
			}
			pos = np
		}

		for pos < n && isWS(line[pos]) {
			pos++
		}
		if pos >= n {
			return 0, nil, 0, false
		}
		sep := line[pos]
		if sep != ',' && sep != '}' {
			return 0, nil, 0, false
		}

		if field == fieldLvl && lvl < 2 {
			return 0, nil, 0, false
		}
		if field == fieldMs && ms < minMs {
			return 0, nil, 0, false
		}
		if found == 7 {
			return lvl, svc, ms, true
		}

		if sep == '}' {
			break
		}
		pos++
		for pos < n && isWS(line[pos]) {
			pos++
		}
		if pos >= n || line[pos] != '"' {
			return 0, nil, 0, false
		}
	}

	if found != 7 {
		return 0, nil, 0, false
	}
	return lvl, svc, ms, true
}

func scanJSONString(b []byte, pos int) (start, end, nextPos int, hasEsc, ok bool) {
	n := len(b)
	pos++ // skip opening '"'
	start = pos
	for pos < n {
		c := b[pos]
		if c == '"' {
			return start, pos, pos + 1, hasEsc, true
		}
		if c == '\\' {
			hasEsc = true
			pos += 2
			if pos > n {
				return 0, 0, pos, false, false
			}
			continue
		}
		if c < 0x20 {
			return 0, 0, pos, false, false
		}
		pos++
	}
	return 0, 0, pos, false, false
}

func parseInt32(b []byte, pos int) (int32, int, bool) {
	n := len(b)
	if pos >= n {
		return 0, pos, false
	}
	neg := false
	if b[pos] == '-' {
		neg = true
		pos++
		if pos >= n {
			return 0, pos, false
		}
	}
	c := b[pos]
	if c < '0' || c > '9' {
		return 0, pos, false
	}
	if c == '0' {
		pos++
		if pos < n && b[pos] >= '0' && b[pos] <= '9' {
			return 0, pos, false
		}
		return 0, pos, true
	}
	u := uint64(c - '0')
	pos++
	for pos < n {
		d := b[pos] - '0'
		if d > 9 {
			break
		}
		u = u*10 + uint64(d)
		if u > 2147483648 {
			return 0, pos, false
		}
		pos++
	}
	if neg {
		return int32(-int64(u)), pos, true
	}
	if u > 2147483647 {
		return 0, pos, false
	}
	return int32(u), pos, true
}

func skipJSONValue(b []byte, pos int, depth int) (int, bool) {
	const maxDepth = 64
	n := len(b)
	if pos >= n || depth > maxDepth {
		return pos, false
	}
	switch b[pos] {
	case '"':
		_, _, np, _, ok := scanJSONString(b, pos)
		return np, ok
	case '{':
		pos++
		for pos < n && isWS(b[pos]) {
			pos++
		}
		if pos < n && b[pos] == '}' {
			return pos + 1, true
		}
		for {
			if pos >= n || b[pos] != '"' {
				return pos, false
			}
			_, _, np, _, ok := scanJSONString(b, pos)
			if !ok {
				return np, false
			}
			pos = np
			for pos < n && isWS(b[pos]) {
				pos++
			}
			if pos >= n || b[pos] != ':' {
				return pos, false
			}
			pos++
			for pos < n && isWS(b[pos]) {
				pos++
			}
			np, ok = skipJSONValue(b, pos, depth+1)
			if !ok {
				return np, false
			}
			pos = np
			for pos < n && isWS(b[pos]) {
				pos++
			}
			if pos >= n {
				return pos, false
			}
			if b[pos] == '}' {
				return pos + 1, true
			}
			if b[pos] != ',' {
				return pos, false
			}
			pos++
			for pos < n && isWS(b[pos]) {
				pos++
			}
		}
	case '[':
		pos++
		for pos < n && isWS(b[pos]) {
			pos++
		}
		if pos < n && b[pos] == ']' {
			return pos + 1, true
		}
		for {
			np, ok := skipJSONValue(b, pos, depth+1)
			if !ok {
				return np, false
			}
			pos = np
			for pos < n && isWS(b[pos]) {
				pos++
			}
			if pos >= n {
				return pos, false
			}
			if b[pos] == ']' {
				return pos + 1, true
			}
			if b[pos] != ',' {
				return pos, false
			}
			pos++
			for pos < n && isWS(b[pos]) {
				pos++
			}
		}
	case 't':
		if pos+4 <= n && b[pos+1] == 'r' && b[pos+2] == 'u' && b[pos+3] == 'e' {
			return pos + 4, true
		}
		return pos, false
	case 'f':
		if pos+5 <= n && b[pos+1] == 'a' && b[pos+2] == 'l' && b[pos+3] == 's' && b[pos+4] == 'e' {
			return pos + 5, true
		}
		return pos, false
	case 'n':
		if pos+4 <= n && b[pos+1] == 'u' && b[pos+2] == 'l' && b[pos+3] == 'l' {
			return pos + 4, true
		}
		return pos, false
	default:
		return skipJSONNumber(b, pos)
	}
}

func skipJSONNumber(b []byte, pos int) (int, bool) {
	n := len(b)
	if pos < n && b[pos] == '-' {
		pos++
	}
	if pos >= n {
		return pos, false
	}
	if b[pos] == '0' {
		pos++
		if pos < n && b[pos] >= '0' && b[pos] <= '9' {
			return pos, false
		}
	} else if b[pos] >= '1' && b[pos] <= '9' {
		pos++
		for pos < n && b[pos] >= '0' && b[pos] <= '9' {
			pos++
		}
	} else {
		return pos, false
	}
	if pos < n && b[pos] == '.' {
		pos++
		if pos >= n || b[pos] < '0' || b[pos] > '9' {
			return pos, false
		}
		for pos < n && b[pos] >= '0' && b[pos] <= '9' {
			pos++
		}
	}
	if pos < n && (b[pos] == 'e' || b[pos] == 'E') {
		pos++
		if pos < n && (b[pos] == '+' || b[pos] == '-') {
			pos++
		}
		if pos >= n || b[pos] < '0' || b[pos] > '9' {
			return pos, false
		}
		for pos < n && b[pos] >= '0' && b[pos] <= '9' {
			pos++
		}
	}
	return pos, true
}

func parseHex4(b []byte) (rune, bool) {
	if len(b) < 4 {
		return 0, false
	}
	var r rune
	for i := 0; i < 4; i++ {
		c := b[i]
		r <<= 4
		switch {
		case c >= '0' && c <= '9':
			r |= rune(c - '0')
		case c >= 'a' && c <= 'f':
			r |= rune(c - 'a' + 10)
		case c >= 'A' && c <= 'F':
			r |= rune(c - 'A' + 10)
		default:
			return 0, false
		}
	}
	return r, true
}

func unescapeJSONString(src, dst []byte) ([]byte, bool) {
	n := len(src)
	for i := 0; i < n; i++ {
		c := src[i]
		if c != '\\' {
			dst = append(dst, c)
			continue
		}
		i++
		if i >= n {
			return nil, false
		}
		switch src[i] {
		case '"':
			dst = append(dst, '"')
		case '\\':
			dst = append(dst, '\\')
		case '/':
			dst = append(dst, '/')
		case 'b':
			dst = append(dst, '\b')
		case 'f':
			dst = append(dst, '\f')
		case 'n':
			dst = append(dst, '\n')
		case 'r':
			dst = append(dst, '\r')
		case 't':
			dst = append(dst, '\t')
		case 'u':
			r, ok := parseHex4(src[i+1:])
			if !ok {
				return nil, false
			}
			i += 4
			if utf16.IsSurrogate(r) {
				if r >= 0xD800 && r <= 0xDBFF && i+6 < n && src[i+1] == '\\' && src[i+2] == 'u' {
					r2, ok2 := parseHex4(src[i+3:])
					if ok2 && r2 >= 0xDC00 && r2 <= 0xDFFF {
						r = utf16.DecodeRune(r, r2)
						i += 6
					} else {
						r = unicode.ReplacementChar
					}
				} else {
					r = unicode.ReplacementChar
				}
			}
			dst = utf8.AppendRune(dst, r)
		default:
			return nil, false
		}
	}
	return dst, true
}

func appendEscapedJSONString(dst, src []byte) []byte {
	start := 0
	for i := 0; i < len(src); i++ {
		c := src[i]
		if c >= 0x20 && c != '"' && c != '\\' {
			continue
		}
		if i > start {
			dst = append(dst, src[start:i]...)
		}
		switch c {
		case '"':
			dst = append(dst, '\\', '"')
		case '\\':
			dst = append(dst, '\\', '\\')
		case '\b':
			dst = append(dst, '\\', 'b')
		case '\f':
			dst = append(dst, '\\', 'f')
		case '\n':
			dst = append(dst, '\\', 'n')
		case '\r':
			dst = append(dst, '\\', 'r')
		case '\t':
			dst = append(dst, '\\', 't')
		default:
			dst = append(dst, '\\', 'u', '0', '0', hexDigits[c>>4], hexDigits[c&0x0f])
		}
		start = i + 1
	}
	if start < len(src) {
		dst = append(dst, src[start:]...)
	}
	return dst
}
