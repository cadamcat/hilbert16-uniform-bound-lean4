import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Segment
import Hilbert16.EliminationNumerics.LocalInverse
/-! # Inverse records across the added free scales

A layout holds the free inputs of its base at their values at the anchors. The
free inputs of the base which are not inputs of the original problem are free
scales added before the recipe; for the recipe they are exogenous, and the
inverse first derivatives of its records in the exogenous inputs, at fixed
physical inputs, are small on a power-sized neighborhood which counts them.
So the bound is asked at every value of the added free scales in a power box
about the anchor values, the original free inputs held at the anchor; the power
of the box is fixed before the record accuracy. The bound is pointwise: the
derivative of the records after the inverse of the derivative of the square, in
the exogenous directions, at every point of a power ball about the anchor.
Source: `05-elimination.tex:84–98,498–499,636–653,950–962`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source} {C : Segment X I E}

namespace Layout

variable (L : Layout C e r)

/-- Substitute the independent coordinates, the old free inputs at given values. -/
def assembleAt (g : Space X.k) (z : Space (X.n + e)) : Space (E.n + E.k) :=
  fun i => Fin.append z g (L.perm.symm i)

/-- The values of the old free inputs at the anchors. -/
def frozenValue (_L : Layout C e r) (a : ℕ) : Space X.k := X.field.freeInput (X.anchors.point (C.index a))

variable {L}

end Layout

end Hilbert16.CleanRoom
