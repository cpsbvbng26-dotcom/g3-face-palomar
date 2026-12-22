module

public import TrinityFaceProof.Basic
public import TrinityFaceProof.Main
public import TrinityFaceProof.Projection

/-!
# TrinityFaceProof — library root for the g3-face-palomar bundle

This root aggregates the proof library that the bundle (items
(1), (2), (3), (4), (5)) depends on: `Basic` (foundation, items
(2) and (5)), `Main` (items (1) and (3), including the conditional
form of the manuscript's §Setting) and `Projection` (item (4), the
projection identity onto `GoldenWindowProof.survivorS`, which is
imported from the pinned `palomar-golden-window` package, not
copied into this repository).
-/
