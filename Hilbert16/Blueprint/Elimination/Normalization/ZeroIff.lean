import Hilbert16.Blueprint.Elimination.Normalization.LeadingNormalization
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems

/-!
# `LeadingNormalization.zero_iff`

One declaration of `Hilbert16.Blueprint.Elimination.Normalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual monomial factor never loses or adds a real zero on the retained
domain. Source: `05-elimination.tex:691–708`. -/
theorem LeadingNormalization.zero_iff {P : RealPacketField Tag F n b}
    (N : LeadingNormalization P) {x : Space (n + k)}
    (hx : x ∈ N.normalized.core.realDomain) : P.value x = 0 ↔ N.normalized.value x = 0 := by
  rw [N.factorization x hx, mul_eq_zero]
  simp only [RealPacketField.monomial, Real.exp_ne_zero, false_or]
