package main

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"testing"
)

func TestSmoke(t *testing.T) {
	frames := make([]byte, 3*256)
	binary.BigEndian.PutUint16(frames[0:], 0xCAFE)
	binary.BigEndian.PutUint16(frames[2:], 0x0007)
	binary.BigEndian.PutUint32(frames[4:], 42)
	for k := 8; k < 256; k++ {
		frames[k] = byte((k * 13) & 0xff)
	}
	binary.BigEndian.PutUint16(frames[256:], 0xBEEF)
	binary.BigEndian.PutUint16(frames[512:], 0xCAFE)
	binary.BigEndian.PutUint16(frames[514:], 0x0011)
	binary.BigEndian.PutUint32(frames[516:], 1001)
	for k := 8; k < 256; k++ {
		frames[512+k] = byte((k*29 + 3) & 0xff)
	}
	hexOut := make([]byte, 3*64)
	seqOut := make([]uint32, 3)
	metaOut := make([]uint32, 1)
	n := processFrames(frames, 3, hexOut, seqOut, metaOut)
	if n != 2 || seqOut[0] != 42 || seqOut[1] != 1001 {
		t.Fatalf("bad n/seq: %d %v", n, seqOut[:2])
	}
	d0 := sha256.Sum256(frames[8:256])
	d2 := sha256.Sum256(frames[520:768])
	if string(hexOut[:64]) != hex.EncodeToString(d0[:]) || string(hexOut[64:128]) != hex.EncodeToString(d2[:]) {
		t.Fatalf("hex mismatch")
	}
	wantXor := (binary.BigEndian.Uint32(d0[:4]) ^ 42 ^ (7 << 16)) ^ (binary.BigEndian.Uint32(d2[:4]) ^ 1001 ^ (0x11 << 16))
	if metaOut[0] != wantXor {
		t.Fatalf("xor mismatch: got %x want %x", metaOut[0], wantXor)
	}
}
