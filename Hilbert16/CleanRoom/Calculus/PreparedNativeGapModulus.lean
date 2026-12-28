import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedContourGapModulus
import Hilbert16.CleanRoom.Calculus.PreparedGoodGapControl
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The common scale-ratio modulus on actual prepared contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- Retained free logarithms use the original good-collar modulus.
Gaps with a dependent endpoint use the positive leading scale on
the actual prepared path. A single vanishing modulus pays the contour
ratio in both cases. Source: `02-flags.tex:409–424,449–505,636–697`;
`04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedGapRatio (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M K : ℝ} (backgroundBound : 0 < M) (constantNonnegative : 0 ≤ K)
    (power : ℕ) :
    ∃ (H : RateThreshold m) (E : VanishingModulus), CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i j, i < j →
            let gap := P.referenceLog i t - P.referenceLog j t
            2 * Real.exp (-gap) * (1 + 4 * K * gap * (1 + Real.log gap) ^ power) ≤ E.value t := by
  classical
  obtain ⟨floor, weighted⟩ := preparedGapRatio_le_sqrt_error constantNonnegative power
  obtain ⟨H₁, common₁, floors⟩ := controlledFamily_preparedAllFloors anchors A backgroundBound
    (show 0 < max 1 floor from zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨c, cPos, H₂, common₂, exponential⟩ :=
    controlledFamily_preparedDependentGap_exponential anchors A backgroundBound
  let oldRatio (i j : Fin m) (order : i < j) := controlledFamily_realGap_exp_le_error A order
  let comparisons (i j : Fin m) : List (RateExpression m × ℝ) :=
    if order : i < j then (oldRatio i j order).choose.comparisons else []
  let H₃ : RateThreshold m :=
    ⟨(List.finRange m).flatMap (fun i => (List.finRange m).flatMap (comparisons i))⟩
  have common₃ : CommonFar A H₃ := by
    intro entry hit
    obtain ⟨i, _, inRow⟩ := List.mem_flatMap.mp hit
    obtain ⟨j, _, inPair⟩ := List.mem_flatMap.mp inRow
    by_cases order : i < j
    · have hPair : entry ∈ (oldRatio i j order).choose.comparisons := by
        simpa only [comparisons, dif_pos order] using inPair
      exact (oldRatio i j order).choose_spec.1 entry hPair
    · simp [comparisons, order] at inPair
  let oldConstant := 16 * Real.exp 1 * A.commonBound
  let e (u : ℝ) := oldConstant * A.geometry_error.value u + Real.exp (-(c * Real.exp u))
  have small : Tendsto e atTop (𝓝 (0 : ℝ)) := by
    have old := A.geometry_error.tends_zero.const_mul oldConstant
    have actual := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Real.tendsto_exp_atTop.const_mul_atTop cPos)
    simpa only [e, Function.comp_apply, mul_zero, add_zero] using old.add actual
  let E₀ : VanishingModulus :=
    ⟨e, fun u => add_nonneg
      (mul_nonneg (by dsimp only [oldConstant]; have := A.commonBound_positive; positivity)
        (A.geometry_error.nonnegative u)) (Real.exp_pos _).le, small⟩
  refine ⟨⟨H₁.comparisons ++ (H₂.comparisons ++ H₃.comparisons)⟩, VanishingModulus.sqrt E₀,
    common₁.append (common₂.append common₃), ?_⟩
  intro a t late ready β smooth bg P i j order gap
  obtain ⟨start₁, rest⟩ := (RateThreshold.ready_append H₁ ⟨H₂.comparisons ++ H₃.comparisons⟩).mp ready
  obtain ⟨start₂, start₃⟩ := (RateThreshold.ready_append H₂ H₃).mp rest
  have floorReady : floor ≤ gap :=
    (le_max_right 1 _).trans ((floors a t late start₁ β smooth bg).2 _ _ order).1
  apply weighted gap (e t) floorReady
  by_cases freeI : i ∈ range F.freeNode
  · by_cases freeJ : j ∈ range F.freeNode
    · have current : (oldRatio i j order).choose.Ready (A.test a).path t := by
        intro entry member
        apply start₃
        apply List.mem_flatMap.mpr
        refine ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
        simpa only [comparisons, dif_pos order] using member
      have estimate := (oldRatio i j order).choose_spec.2 a t late current
      have iEq := congrFun (FreePath.withReferenceBackground_log_eq (A.test a).path β smooth freeI) t
      have jEq := congrFun (FreePath.withReferenceBackground_log_eq (A.test a).path β smooth freeJ) t
      dsimp only [gap]
      change Real.exp (-(P.referenceLog i t - P.referenceLog j t)) ≤ e t
      rw [show -(P.referenceLog i t - P.referenceLog j t) =
          (A.test a).path.referenceLog j t - (A.test a).path.referenceLog i t by
        change -(P.referenceLog i t - P.referenceLog j t) = _
        rw [show P.referenceLog i t = (A.test a).path.referenceLog i t from iEq,
          show P.referenceLog j t = (A.test a).path.referenceLog j t from jEq]
        ring]
      exact estimate.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr (neg_le_neg (exponential a t late start₂ β smooth bg _ _ order
        (Or.inr freeJ)))).trans (le_add_of_nonneg_left (by
          dsimp only [oldConstant]
          exact mul_nonneg (by have := A.commonBound_positive; positivity) (A.geometry_error.nonnegative t)))
  · exact (Real.exp_le_exp.mpr (neg_le_neg (exponential a t late start₂ β smooth bg _ _ order
      (Or.inl freeI)))).trans (le_add_of_nonneg_left (by
        dsimp only [oldConstant]
        exact mul_nonneg (by have := A.commonBound_positive; positivity) (A.geometry_error.nonnegative t)))

#print axioms controlledFamily_preparedGapRatio

end Hilbert16.CleanRoom
