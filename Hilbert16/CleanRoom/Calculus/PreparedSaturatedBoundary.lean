import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedLastDependentRow
import Hilbert16.CleanRoom.Calculus.PreparedRealLowerRate
import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
/-! # The real dependent-to-free boundary of a saturated flag -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint
open scoped ContDiff

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- The selected stage's saturated flag fixes the free run after a
dependent node and through its leading child. It is the same run in
every admitted test of this signature. Source: `02-flags.tex:51–71,232–239,470–493`. -/
theorem PacketRegimeWitness.freeRunToLeadingChild (anchors : PacketRegimeWitness C)
    {d e c : Fin m} (next : e.val = d.val + 1) (child : LeadingChild F d c)
    (free : e ∈ range F.freeNode) :
    ∀ l, e ≤ l → l ≤ c → l ∈ range F.freeNode := by
  have step : d < e := Fin.lt_def.mpr (by omega)
  intro l left right
  exact Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.free_of_between_leading
    anchors.flag_saturated child.1 next free child (step.trans_le left) right

/-- At the boundary following a dependent node, the common cap control
and the actual later suffix pay the real logarithmic gap and the speed
gap. Its relative speed is bounded by the first succeeding free rate.
Source: `02-flags.tex:470–493`; `04-calculus.tex:46–57,795–812`. -/
theorem controlledFamily_preparedSaturatedBoundaryComparable (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {d e c : Fin m}
    (next : e.val = d.val + 1) (child : LeadingChild F d c) (freeE : e ∈ range F.freeNode)
    {M T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    ∃ (floor : ℝ) (H : RateThreshold m), CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          |β t d| ≤ M → |deriv (fun u => β u d) t| ≤ M →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ReferenceTailBounds P d t floor →
          let gap := P.referenceLog d t - P.referenceLog e t
          let speedGap := P.rate d t - P.rate e t
          T ≤ gap ∧ T ≤ speedGap ∧ speedGap / gap ≤ 6 * P.rate e t ∧ gap / 2 ≤ speedGap ∧
            F.coefficient d c * P.scale c t / 4 ≤ gap ∧ speedGap ≤ 6 * P.rate c t * gap ∧
            P.referenceLog d t ≤ 6 * gap := by
  let η := F.coefficient d c / 4
  have positive : 0 < η := div_pos child.2.2.1 (by norm_num)
  have order : e ≤ c := Fin.le_def.mpr (by have lt := Fin.lt_def.mp child.2.1; omega)
  have run := PacketRegimeWitness.freeRunToLeadingChild anchors next child freeE
  obtain ⟨floor, rows⟩ := dependentRow_of_referenceTailBounds child hM hT
  obtain ⟨H, common, caps⟩ := controlledFamily_preparedFirstFree_small A next order child run positive
  refine ⟨max 3 floor, H, common, ?_⟩
  intro a t late ready β smooth hValue hRate P tail gap speedGap
  let O := A.test a
  have room (l : Fin m) : (O.geometry.room true l).start < t :=
    ((O.geometry.common_start true l).trans O.geometry_backstep).trans_lt late
  have started : P.start < t := O.geometry.path_start.trans_lt
    ((O.geometry.common_start true e) ▸ room e)
  have rowFloor : ReferenceTailBounds P d t floor := by
    refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
    · exact ⟨(le_max_right _ _).trans (tail.1 i hi).1, (le_max_right _ _).trans (tail.1 i hi).2⟩
    · exact ⟨(le_max_right _ _).trans (tail.2 i j hi hj).1,
        (le_max_right _ _).trans (tail.2 i j hi hj).2⟩
  have row := rows P t started rowFloor hValue hRate
  have cap := caps a t late ready β smooth
  have smallLog : P.referenceLog e t ≤ F.coefficient d c * P.scale c t / 4 :=
    cap.1.trans_eq (by dsimp only [η]; ring)
  have smallRate : P.rate e t ≤ F.coefficient d c * (P.scale c t * P.rate c t) / 4 :=
    cap.2.trans_eq (by dsimp only [η]; ring)
  have gLower : F.coefficient d c * P.scale c t / 4 ≤ gap := by
    change F.coefficient d c * P.scale c t / 4 ≤ P.referenceLog d t - P.referenceLog e t
    linarith only [row.1.2.1, smallLog]
  have rateLower : F.coefficient d c * (P.scale c t * P.rate c t) / 4 ≤ speedGap := by
    change F.coefficient d c * (P.scale c t * P.rate c t) / 4 ≤ P.rate d t - P.rate e t
    linarith only [row.2.2.1, smallRate]
  have gPositive : 0 < gap := hT.trans_le (row.1.1.trans gLower)
  have rateEq (l : Fin m) (free : l ∈ range F.freeNode) : P.rate l = O.path.rate l :=
    congrArg deriv (FreePath.withReferenceBackground_log_eq O.path β smooth free)
  have eRate : 0 ≤ P.rate e t := by
    rw [rateEq e freeE]
    exact (O.geometry.rates_positive true e t (room e)).le
  have cRate : 0 ≤ P.rate c t := by
    rw [rateEq c (run c order le_rfl)]
    exact (O.geometry.rates_positive true c t (room c)).le
  have cLeE : P.rate c t ≤ P.rate e t := by
    rw [rateEq c (run c order le_rfl), rateEq e freeE]
    rcases order.lt_or_eq with strict | same
    · exact (O.geometry.real_rate_order true e e c t (room e) strict).le
    · exact le_of_eq (congrArg (fun l => O.path.rate l t) same.symm)
  have eAfter : d < e := Fin.lt_def.mpr (by omega)
  have eLog : 0 ≤ P.referenceLog e t := (by norm_num : (0 : ℝ) ≤ 3).trans
    ((le_max_left _ _).trans (tail.1 e eAfter).1)
  have speedLarge : 3 ≤ P.rate c t := (le_max_left _ _).trans (tail.1 c child.2.1).2
  have gapUpper : gap ≤ 3 * F.coefficient d c * P.scale c t / 2 :=
    (sub_le_self _ eLog).trans row.1.2.2
  have half : gap / 2 ≤ speedGap := leadingValue_half_le_speed child.2.2.1 speedLarge gapUpper rateLower
  have leadingRate : speedGap ≤ (6 * P.rate c t) * gap := calc
    speedGap ≤ P.rate d t := sub_le_self _ eRate
    _ ≤ 3 * F.coefficient d c * (P.scale c t * P.rate c t) / 2 := row.2.2.2
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right gLower cRate]
  refine ⟨row.1.1.trans gLower, row.2.1.trans rateLower, (div_le_iff₀ gPositive).mpr ?_,
    half, gLower, leadingRate, by linarith only [row.1.2.2, gLower]⟩
  exact leadingRate.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cLeE (by norm_num)) gPositive.le)

/-- Retain the gap's actual leading scale at the dependent boundary.
Source: `02-flags.tex:470–499`. -/
theorem controlledFamily_preparedSaturatedBoundaryLeading (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {d e c : Fin m}
    (next : e.val = d.val + 1) (child : LeadingChild F d c) (freeE : e ∈ range F.freeNode)
    {M T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    ∃ (floor : ℝ) (H : RateThreshold m), CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          |β t d| ≤ M → |deriv (fun u => β u d) t| ≤ M →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ReferenceTailBounds P d t floor →
          let gap := P.referenceLog d t - P.referenceLog e t
          let speedGap := P.rate d t - P.rate e t
          T ≤ gap ∧ T ≤ speedGap ∧ speedGap / gap ≤ 6 * P.rate e t ∧ gap / 2 ≤ speedGap ∧
            F.coefficient d c * P.scale c t / 4 ≤ gap ∧ speedGap ≤ 6 * P.rate c t * gap := by
  obtain ⟨floor, H, common, serve⟩ :=
    controlledFamily_preparedSaturatedBoundaryComparable anchors A next child freeE hM hT
  refine ⟨floor, H, common, ?_⟩
  intro a t late ready β smooth hValue hRate P tail
  have known := serve a t late ready β smooth hValue hRate tail
  exact ⟨known.1, known.2.1, known.2.2.1, known.2.2.2.1, known.2.2.2.2.1, known.2.2.2.2.2.1⟩


/-- Real lower and relative rate bounds across the last dependent node.
Source: `02-flags.tex:470–499`. -/
theorem controlledFamily_preparedSaturatedBoundaryRates (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {d e c : Fin m}
    (next : e.val = d.val + 1) (child : LeadingChild F d c) (freeE : e ∈ range F.freeNode)
    {M T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    ∃ (floor : ℝ) (H : RateThreshold m), CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          |β t d| ≤ M → |deriv (fun u => β u d) t| ≤ M →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ReferenceTailBounds P d t floor →
          let gap := P.referenceLog d t - P.referenceLog e t
          let speedGap := P.rate d t - P.rate e t
          T ≤ gap ∧ T ≤ speedGap ∧ speedGap / gap ≤ 6 * P.rate e t ∧ gap / 2 ≤ speedGap := by
  obtain ⟨floor, H, common, ranges⟩ := controlledFamily_preparedSaturatedBoundaryLeading
    anchors A next child freeE hM hT
  refine ⟨floor, H, common, ?_⟩
  intro a t late ready β smooth hValue hRate P tail
  have known := ranges a t late ready β smooth hValue hRate tail
  exact ⟨known.1, known.2.1, known.2.2.1, known.2.2.2.1⟩

/-- The selected saturated free run pays the boundary's absolute floors
and relative speed on the same prepared path.
Source: `02-flags.tex:470–499`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedSaturatedBoundary (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {d e c : Fin m}
    (next : e.val = d.val + 1) (child : LeadingChild F d c) (freeE : e ∈ range F.freeNode)
    {M T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    ∃ (floor : ℝ) (H : RateThreshold m), CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          |β t d| ≤ M → |deriv (fun u => β u d) t| ≤ M →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ReferenceTailBounds P d t floor →
          let gap := P.referenceLog d t - P.referenceLog e t
          let speedGap := P.rate d t - P.rate e t
          T ≤ gap ∧ T ≤ speedGap ∧ speedGap / gap ≤ 6 * P.rate e t := by
  obtain ⟨floor, H, common, ranges⟩ := controlledFamily_preparedSaturatedBoundaryRates
    anchors A next child freeE hM hT
  refine ⟨floor, H, common, ?_⟩
  intro a t late ready β smooth hValue hRate P tail
  have known := ranges a t late ready β smooth hValue hRate tail
  exact ⟨known.1, known.2.1, known.2.2.1⟩

#print axioms PacketRegimeWitness.freeRunToLeadingChild
#print axioms controlledFamily_preparedSaturatedBoundary
#print axioms controlledFamily_preparedSaturatedBoundaryRates
#print axioms controlledFamily_preparedSaturatedBoundaryComparable
#print axioms controlledFamily_preparedSaturatedBoundaryLeading

end Hilbert16.CleanRoom
