import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Slice
/-! # Clearance at the earlier working side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.FlagContours

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- Read the later side barrier at the earlier side if that point lies
in its tested room. A nonpositive value forces the later side inward.
The paid width then fits the earlier upper edge.
Source: 02-flags.tex:581–630,659–697;
03-separation.tex:91–112,142–147,191–205. -/
theorem AngularGeometry.side_le_of_earlier_barrier
    (old : AngularGeometry P) (new : AngularGeometry Q) (sign : Bool) (j : Fin m) (u : ℝ)
    (earlier : (old.room sign j).start < u) (later : (new.room sign j).start < u)
    (edge : (new.room sign j).lower u < (old.room sign j).side u)
    (barrier : let z := atHeight sign u ((old.room sign j).side u)
      z ∈ (new.room sign j).domain → (new.sideDefining sign j z).re ≤ 0) :
    (new.room sign j).side u ≤ (old.room sign j).side u := by
  by_contra! beyond
  let z := atHeight sign u ((old.room sign j).side u)
  have upper : (new.room sign j).side u < (new.room sign j).upper u := by
    linarith [(new.room sign j).ordered u later, (new.room sign j).side_positive u later]
  have inside : z ∈ (new.room sign j).domain := by
    change (new.room sign j).start < z.re ∧ (new.room sign j).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (new.room sign j).upper z.re
    dsimp [z]
    rw [atHeight_re, signedHeight_atHeight]
    exact ⟨later, edge, beyond.trans upper⟩
  have positive : 0 < (new.sideDefining sign j z).re :=
    new.inward_positive sign j z inside (by simpa only [z, signedHeight_atHeight, atHeight_re] using beyond)
  exact (not_le_of_gt positive) (barrier inside)

#print axioms AngularGeometry.side_le_of_earlier_barrier
end Hilbert16.Blueprint
