package runner

import "math/rand/v2"

type chance = rand.Rand

// chanceOf gives the same numbers each time for the same seed and case.
func chanceOf(seed, at uint64) *chance { return rand.New(rand.NewPCG(seed, at)) }
