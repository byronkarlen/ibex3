package main

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
)

const (
	frameSize     = 256
	headerSize    = 8
	frameMagic    = 0xCAFE
	hexDigestSize = sha256.Size * 2
)

func processFrames(frames []byte, numFrames int32, hexOut []byte, seqOut []uint32, metaOut []uint32) int32 {
	var validCount int32
	var xorCheck uint32

	for i := int32(0); i < numFrames; i++ {
		base := int(i) * frameSize
		frame := frames[base : base+frameSize]

		if binary.BigEndian.Uint16(frame[0:2]) != frameMagic {
			continue
		}
		flags := binary.BigEndian.Uint16(frame[2:4])
		seq := binary.BigEndian.Uint32(frame[4:8])

		digest := sha256.Sum256(frame[headerSize:frameSize])

		hexOff := int(validCount) * hexDigestSize
		hex.Encode(hexOut[hexOff:hexOff+hexDigestSize], digest[:])

		seqOut[validCount] = seq
		xorCheck ^= binary.BigEndian.Uint32(digest[:4]) ^ seq ^ (uint32(flags) << 16)
		validCount++
	}

	if len(metaOut) > 0 {
		metaOut[0] = xorCheck
	}
	return validCount
}
