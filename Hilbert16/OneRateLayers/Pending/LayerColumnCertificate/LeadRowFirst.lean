import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
/-! # First coefficient of the leading logarithmic dependency -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S}

/-- The first index of a nonzero exponent tuple is the least index of a nonzero entry. -/
private theorem leadRow_flagFirstIndex_eq_find {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν = Nat.find h := by
  classical
  rw [flagFirstIndex, dif_pos h]

/-- The first index of a nonzero exponent tuple lies below the number of coordinates. -/
private theorem leadRow_flagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [leadRow_flagFirstIndex_eq_find h]
  exact (Nat.find_spec h).1

/-- The entry of a nonzero exponent tuple at its first index is nonzero. -/
private theorem leadRow_flagFirstIndex_ne_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    ν ⟨flagFirstIndex ν, leadRow_flagFirstIndex_lt_of_exists h⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, leadRow_flagFirstIndex_lt_of_exists h⟩ : Fin m) =
      ⟨Nat.find h, (Nat.find_spec h).1⟩ := Fin.ext (leadRow_flagFirstIndex_eq_find h)
  rw [hidx]
  exact (Nat.find_spec h).2

/-- As in the layerLeadRow_first in PrefixWeightedRoomGrowth.lean.
The primary logarithm property makes the leading node dependent. F.leading gives a
positive first coefficient, and Nat.find_min for flagFirstIndex identifies its node.
Earlier coefficients vanish by the same F.leading witness.
Source: `02-flags.tex:33–49`; `07-regular.tex:449–455`. -/
theorem layer_columnLeadRow_first (A : PrimitiveFlagMap (.layer S C) D) :
    ∃ f : Fin m, flagFirstIndex (F.coefficient (layerLeadNode A)) = f.val ∧
      0 < F.coefficient (layerLeadNode A) f ∧
      ∀ l : Fin m, l.val < f.val → F.coefficient (layerLeadNode A) l = 0 := by
  have hdep : layerLeadNode A ∉ Set.range F.freeNode :=
    (layerPrimary A).primary_logs (layerLeadNode A) (ne_of_gt (layerLeadCoeff_pos A))
  obtain ⟨j', -, hpos, hzero⟩ := F.leading (layerLeadNode A) hdep
  have hex : ∃ l : ℕ, ∃ hl : l < m,
      F.coefficient (layerLeadNode A) ⟨l, hl⟩ ≠ 0 :=
    ⟨j'.val, j'.isLt, by simpa using hpos.ne'⟩
  have hfind_le : flagFirstIndex (F.coefficient (layerLeadNode A)) ≤ j'.val := by
    rw [leadRow_flagFirstIndex_eq_find hex]
    exact Nat.find_min' hex ⟨j'.isLt, by simpa using hpos.ne'⟩
  let f : Fin m := ⟨flagFirstIndex (F.coefficient (layerLeadNode A)),
    leadRow_flagFirstIndex_lt_of_exists hex⟩
  refine ⟨f, rfl, ?_, ?_⟩
  · rcases lt_or_eq_of_le hfind_le with hlt | heq
    · exact absurd (hzero f (Fin.lt_def.mpr hlt)) (leadRow_flagFirstIndex_ne_of_exists hex)
    · have hidx : f = j' := Fin.ext heq
      rw [hidx]
      exact hpos
  · intro l hl
    have hl' : l.val < flagFirstIndex (F.coefficient (layerLeadNode A)) := hl
    exact hzero l (Fin.lt_def.mpr (by omega))

end Hilbert16.OneRateLayers
