module

public import G3Face.Solution

/-!
# Axiom check for the Palomar bundle (Solution surface)

`#print axioms` for the nine compared theorems of `G3Face/Solution.lean`
(the `TrinityFace` namespace). Expected: each theorem depends only
on the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean AxiomCheck.lean` after
`lake build G3Face.Challenge G3Face.Solution`. This file is not a build target.
-/

#print axioms TrinityFace.D_all_eq
#print axioms TrinityFace.Φ_all_eq
#print axioms TrinityFace.D_cond_eq
#print axioms TrinityFace.Φ_cond_eq
#print axioms TrinityFace.Φ_cond_eq_Φ_all
#print axioms TrinityFace.Q_eq_empty_of_lt_half
#print axioms TrinityFace.square_subset_Q
#print axioms TrinityFace.Q_eq_four
#print axioms TrinityFace.projection_eq_survivorS
