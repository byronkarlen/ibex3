package main

const (
	classUser   uint8 = 1 << iota // [a-z0-9_-]
	classStatic                   // [a-z0-9._/-]
)

var charClass = func() [256]uint8 {
	var t [256]uint8
	for c := byte('a'); c <= 'z'; c++ {
		t[c] = classUser | classStatic
	}
	for c := byte('0'); c <= '9'; c++ {
		t[c] = classUser | classStatic
	}
	t['_'] = classUser | classStatic
	t['-'] = classUser | classStatic
	t['.'] = classStatic
	t['/'] = classStatic
	return t
}()

func allUserChars(b []byte) bool {
	for _, c := range b {
		if charClass[c]&classUser == 0 {
			return false
		}
	}
	return true
}

func allDigits(b []byte) bool {
	for _, c := range b {
		if c-'0' > 9 {
			return false
		}
	}
	return true
}

func allStaticChars(b []byte) bool {
	for _, c := range b {
		if charClass[c]&classStatic == 0 {
			return false
		}
	}
	return true
}

func classifyPaths(paths []byte, starts []int32, ends []int32, numPaths int32, countsOut []int32) int32 {
	var counts [8]int32
	var checksum int32

	if numPaths > 0 {
		nPaths := int(numPaths)
		starts = starts[:nPaths:nPaths]
		ends = ends[:nPaths:nPaths]

		for idx := 0; idx < nPaths; idx++ {
			p := paths[starts[idx]:ends[idx]]
			n := len(p)
			bucket := int32(7)

			if n >= 7 && p[0] == '/' {
				switch p[1] {
				case 'h':
					if n == 7 && string(p) == "/health" {
						bucket = 0
					}

				case 'v':
					i := 2
					for i < n && p[i]-'0' <= 9 {
						i++
					}
					if i > 2 && i < n && p[i] == '/' {
						rest := p[i+1:]
						if len(rest) > 0 {
							switch rest[0] {
							case 'e':
								if i == 3 && p[2] == '1' && string(rest) == "events" {
									bucket = 1
								}
							case 'm':
								if i == 3 && p[2] == '1' && string(rest) == "metrics" {
									bucket = 2
								}
							case 'a':
								if i == 3 && p[2] == '1' && string(rest) == "auth/login" {
									bucket = 3
								}
							case 'u':
								if len(rest) > 6 && string(rest[:6]) == "users/" && allUserChars(rest[6:]) {
									bucket = 4
								}
							case 'o':
								if len(rest) > 7 && string(rest[:7]) == "orders/" && allDigits(rest[7:]) {
									bucket = 5
								}
							}
						}
					}

				case 's':
					if n >= 12 && string(p[:8]) == "/static/" {
						midEnd := 0
						switch p[n-1] {
						case 's':
							if p[n-2] == 'j' && p[n-3] == '.' {
								midEnd = n - 3
							} else if n >= 13 && p[n-2] == 's' && p[n-3] == 'c' && p[n-4] == '.' {
								midEnd = n - 4
							}
						case 'g':
							if n >= 13 && p[n-2] == 'n' && p[n-3] == 'p' && p[n-4] == '.' {
								midEnd = n - 4
							}
						}
						if midEnd > 8 && allStaticChars(p[8:midEnd]) {
							bucket = 6
						}
					}
				}
			}

			counts[bucket&7]++
			checksum += int32(idx+1) * (bucket + 1)
		}
	}

	copy(countsOut[:8], counts[:])
	return checksum
}
