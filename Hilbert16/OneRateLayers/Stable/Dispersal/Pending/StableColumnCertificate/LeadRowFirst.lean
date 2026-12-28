import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
/-! # First coefficient of the leading logarithmic dependency -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}

/-- The first index of a tuple with a nonzero entry is the least index of a nonzero entry. -/
private theorem flagFirstIndex_eq_leastNonzero {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν = Nat.find h := by
  classical
  rw [flagFirstIndex, dif_pos h]

/-- The first index of a tuple with a nonzero entry is below the length. -/
private theorem flagFirstIndex_lt_of_nonzero {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [flagFirstIndex_eq_leastNonzero h]
  exact (Nat.find_spec h).1

/-- The entry at the first index of a tuple with a nonzero entry is nonzero. -/
private theorem flagFirstIndex_entry_ne_zero {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    ν ⟨flagFirstIndex ν, flagFirstIndex_lt_of_nonzero h⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, flagFirstIndex_lt_of_nonzero h⟩ : Fin m) =
      ⟨Nat.find h, (Nat.find_spec h).1⟩ := Fin.ext (flagFirstIndex_eq_leastNonzero h)
  rw [hidx]
  exact (Nat.find_spec h).2

/-- As in the stableLeadRow_first in PrefixWeightedRoomGrowth.lean.
The primary logarithm property makes the leading node dependent. F.leading gives a
positive first coefficient, and Nat.find_min for flagFirstIndex identifies its node.
Earlier coefficients vanish by the same F.leading witness.
Source: `02-flags.tex:33–49`; `07-regular.tex:449–455`. -/
theorem stable_columnLeadRow_first (A : PrimitiveFlagMap (.stable S C) D) :
    ∃ f : Fin m, flagFirstIndex (F.coefficient (stableLeadNode A)) = f.val ∧
      0 < F.coefficient (stableLeadNode A) f ∧
      ∀ l : Fin m, l.val < f.val → F.coefficient (stableLeadNode A) l = 0 := by
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) (ne_of_gt (stableLeadCoeff_pos A))
  obtain ⟨j', hij', hpos, hzero⟩ := F.leading (stableLeadNode A) hdep
  have hex : ∃ l : ℕ, ∃ hl : l < m,
      F.coefficient (stableLeadNode A) ⟨l, hl⟩ ≠ 0 :=
    ⟨j'.val, j'.isLt, by simpa using hpos.ne'⟩
  have hfind_le : flagFirstIndex (F.coefficient (stableLeadNode A)) ≤ j'.val := by
    rw [flagFirstIndex_eq_leastNonzero hex]
    exact Nat.find_min' hex ⟨j'.isLt, by simpa using hpos.ne'⟩
  let f : Fin m := ⟨flagFirstIndex (F.coefficient (stableLeadNode A)),
    flagFirstIndex_lt_of_nonzero hex⟩
  refine ⟨f, rfl, ?_, ?_⟩
  · rcases lt_or_eq_of_le hfind_le with hlt | heq
    · exact absurd (hzero f (Fin.lt_def.mpr hlt)) (flagFirstIndex_entry_ne_zero hex)
    · have hidx : f = j' := Fin.ext heq
      rw [hidx]
      exact hpos
  · intro l hl
    have hl' : l.val < flagFirstIndex (F.coefficient (stableLeadNode A)) := hl
    exact hzero l (Fin.lt_def.mpr (by omega))

end Hilbert16.OneRateLayers
