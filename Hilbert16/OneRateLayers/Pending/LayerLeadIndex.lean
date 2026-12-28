import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.Pending.LayerExponentPos
/-!
# The first index of the inverse leading clock
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem flagFirstIndex_eq_find {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν = Nat.find h := by
  classical
  rw [flagFirstIndex, dite_eq_left h]

private theorem flagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [flagFirstIndex_eq_find h]
  exact (Nat.find_spec h).1

private theorem flagFirstIndex_ne_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    ν ⟨flagFirstIndex ν, flagFirstIndex_lt_of_exists h⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, flagFirstIndex_lt_of_exists h⟩ : Fin m) =
      ⟨Nat.find h, (Nat.find_spec h).1⟩ := Fin.ext (flagFirstIndex_eq_find h)
  rw [hidx]
  exact (Nat.find_spec h).2

/-- The first index of the inverse leading clock lies strictly between the leading node and `m`. -/
theorem layerInverseIndex_bounds {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    (layerLeadNode A).val < layerInverseIndex A ∧ layerInverseIndex A < m := by
  have hspec := (layerPrimary A).positive_leading.choose_spec
  have hpos : 0 < (layerPrimary A).coefficient (layerLeadNode A) := by
    simpa only [layerLeadNode] using hspec.1
  have hdep : layerLeadNode A ∉ Set.range F.freeNode :=
    (layerPrimary A).primary_logs (layerLeadNode A) hpos.ne'
  obtain ⟨j₀, hij, hjpos, hjzero⟩ := F.leading (layerLeadNode A) hdep
  have hex : ∃ l : ℕ, ∃ hl : l < m, F.coefficient (layerLeadNode A) ⟨l, hl⟩ ≠ 0 :=
    ⟨j₀.val, j₀.isLt, by simpa using hjpos.ne'⟩
  constructor
  · dsimp only [layerInverseIndex]
    by_contra hnot
    have hle : flagFirstIndex (F.coefficient (layerLeadNode A)) ≤ (layerLeadNode A).val :=
      Nat.le_of_not_lt hnot
    have hlt : (⟨flagFirstIndex (F.coefficient (layerLeadNode A)),
        flagFirstIndex_lt_of_exists hex⟩ : Fin m) < j₀ :=
      Fin.lt_def.mpr (lt_of_le_of_lt hle (Fin.lt_def.mp hij))
    exact flagFirstIndex_ne_of_exists hex (hjzero _ hlt)
  · dsimp only [layerInverseIndex]
    exact flagFirstIndex_lt_of_exists hex

end Hilbert16.OneRateLayers
