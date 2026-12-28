import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedDependentOrdering
import Hilbert16.CleanRoom.Calculus.PreparedLeadingPolylog
import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
/-! # The real relative speed between successive dependent logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- The adjacent dependent gap has positive speed and its relative speed
costs at most six times the next speed. The positive first coefficient is
the one selected by the original flag, and its index is later than the
earlier row. Source: `02-flags.tex:409–424,495–505`. -/
theorem dependentAdjacentGap_relativeSpeed (anchors : FlagSequence F)
    {i j : Fin m} (next : j.val = i.val + 1)
    (depI : i ∉ range F.freeNode) (depJ : j ∉ range F.freeNode)
    {M : ℝ} (hM : 0 < M) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (t : ℝ), P.start < t →
      ReferenceTailBounds P i t floor →
      |P.referenceBackground t i - P.referenceBackground t j| ≤ M →
      |deriv (fun u => P.referenceBackground u i) t - deriv (fun u => P.referenceBackground u j) t| ≤ M →
      let gap := P.referenceLog i t - P.referenceLog j t
      let speed := P.rate i t - P.rate j t
      0 < gap ∧ 0 < speed ∧ speed / gap ≤ 6 * P.rate j t := by
  have ordered : i < j := Fin.lt_def.mpr (by omega)
  obtain ⟨c, later, positive, earlier, _⟩ := FlagSequence.dependentGapLeading anchors ordered depI depJ
  have jLeC : j ≤ c := Fin.le_def.mpr (by have := Fin.lt_def.mp later; omega)
  obtain ⟨floor, leading⟩ := dependentGap_of_referenceTailBounds depI depJ later positive earlier hM one_pos
  refine ⟨max 1 floor, ?_⟩
  intro P t started ready bg dBg gap speed
  have inFloor : ReferenceTailBounds P i t floor := by
    refine ⟨fun l hl => ?_, fun l l' hl hl' => ?_⟩
    · exact ⟨(le_max_right _ _).trans (ready.1 l hl).1, (le_max_right _ _).trans (ready.1 l hl).2⟩
    · exact ⟨(le_max_right _ _).trans (ready.2 l l' hl hl').1,
        (le_max_right _ _).trans (ready.2 l l' hl hl').2⟩
  let a := F.coefficient i c - F.coefficient j c
  let f := P.referenceLog c t
  let v := P.rate c t
  have aPos : 0 < a := positive
  have vOne : 1 ≤ v := (le_max_left _ _).trans (ready.1 c later).2
  have vLe : v ≤ P.rate j t := by
    rcases jLeC.lt_or_eq with before | equal
    · have h := (le_max_left _ _).trans (ready.2 j c ordered before).2
      change v ≤ P.rate j t
      linarith only [h]
    · exact le_of_eq (congrArg (fun l => P.rate l t) equal.symm)
  obtain ⟨⟨valueOne, valueLow, valueHigh⟩, ⟨rateOne, rateLow, rateHigh⟩⟩ :=
    leading P t started inFloor bg dBg
  change 1 ≤ a * Real.exp f / 4 at valueOne
  change a * Real.exp f / 2 ≤ gap at valueLow
  change gap ≤ 3 * a * Real.exp f / 2 at valueHigh
  change 1 ≤ a * (Real.exp f * v) / 4 at rateOne
  change a * (Real.exp f * v) / 2 ≤ speed at rateLow
  change speed ≤ 3 * a * (Real.exp f * v) / 2 at rateHigh
  have gapPos : 0 < gap := by linarith only [valueOne, valueLow]
  have speedPos : 0 < speed := by linarith only [rateOne, rateLow]
  have comparison := leadingValue_speedBounds aPos vOne
    (show a * Real.exp f / 4 ≤ gap by linarith only [valueOne, valueLow]) valueHigh
    (show a * (Real.exp f * v) / 4 ≤ speed by linarith only [rateOne, rateLow]) rateHigh
  refine ⟨gapPos, speedPos, (div_le_iff₀ gapPos).mpr ?_⟩
  exact comparison.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left vLe (by norm_num)) gapPos.le)

#print axioms dependentAdjacentGap_relativeSpeed

end Hilbert16.CleanRoom
