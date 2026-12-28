import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ChartBounds
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLaterBound.LaterBoundMotion
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Sufficient clock-bound and ball-restricted proofs of `MixedSeparatedChart.later_bound`

Whenever `(X.baseData.clock 0).value` and `mixedSepDetuningOrdinary X.baseData c₀` are uniformly
bounded on a set `U ⊆ X.baseData.ordinaryDomain` (in particular, on the inner chart ball
`Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius)` and on
`((X.baseRooms.presentation ν hν).restrictBall X.radius X.radius_pos).extractDomain j`), the
conclusion of `MixedSeparatedChart.later_bound` holds uniformly for all
`x ∈ (X.baseRooms.presentation ν hν).extractDomain j` with `complexOrdinaryPart x ∈ U`.
-/

noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLaterBoundDiagnostic

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

/-- **Sufficient condition for `MixedSeparatedChart.later_bound`.**
On any ordinary subset `U` where `(X.baseData.clock 0).value` and
`mixedSepDetuningOrdinary X.baseData c₀` are uniformly bounded by `K₀` and `K_H`, the conclusion
of `MixedSeparatedChart.later_bound` holds for all `x ∈ (X.baseRooms.presentation ν hν).extractDomain j`
with `complexOrdinaryPart x ∈ U`. -/
theorem later_bound_of_clock_detuning_bound (X : MixedSeparatedChart G c₀ word A)
    {U : Set (ComplexSpace n)} {K₀ K_H : ℝ}
    (hK₀ : ∀ w ∈ U, ‖(X.baseData.clock 0).value w‖ ≤ K₀)
    (hKH : ∀ w ∈ U, ‖mixedSepDetuningOrdinary X.baseData c₀ w‖ ≤ K_H) :
    ∀ ν (hν : 0 ≤ ν) (j : ℕ), (mixedLeadNode A).val < j → ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ x ∈ (X.baseRooms.presentation ν hν).extractDomain j,
        complexOrdinaryPart x ∈ U →
        (∀ t, (X.baseRooms.presentation ν hν).Early (j + 1) t →
          ¬ (X.baseRooms.presentation ν hν).Early j t →
          ‖(X.baseRooms.presentation ν hν).argument t x‖ ≤ ρ / 4) →
        ∀ y : (Fin (X.baseRooms.presentation ν hν).count → ℂ) × ComplexSpace n,
          y.2 = ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).2 →
          (∀ t, ‖y.1 t - ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).1 t‖ ≤ ρ) →
          y ∈ mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) ∧
            ‖(X.baseRooms.presentation ν hν).value y‖ ≤ M := by
  classical
  intro ν hν j hl
  let Q := X.baseRooms.size ν
  let rν := X.baseRooms.radius ν
  have hrν : 0 < rν := X.baseRooms.radius_pos ν
  obtain ⟨M₀, hM₀⟩ := X.baseRooms.wide_bounded ν hν
  obtain ⟨C, hCpos, hmot⟩ := sep_theta_delta_motion_same_ord X Q rν |K₀| |K_H|
    hrν (abs_nonneg K₀) (abs_nonneg K_H)
  let ρ : ℝ := min (4 / 5) (min (2 / 5 * rν) (min (1 / 16) (rν / 4) / (5 / 4 * C)))
  have hρpos : 0 < ρ := by
    refine lt_min (by norm_num) (lt_min (by positivity) (div_pos (lt_min (by norm_num) (by positivity)) (by positivity)))
  have hρ45 : ρ ≤ 4 / 5 := min_le_left _ _
  have hρ1 : ρ ≤ 1 := hρ45.trans (by norm_num)
  have hρr : 5 / 4 * ρ ≤ rν / 2 := by
    have : ρ ≤ 2 / 5 * rν := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hCρ : C * (5 / 4 * ρ) ≤ min (1 / 16) (rν / 4) := by
    have h1 : ρ ≤ min (1 / 16) (rν / 4) / (5 / 4 * C) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (show 0 < 5 / 4 * C by positivity)).mp h1
    linarith
  refine ⟨ρ, max M₀ 0, hρpos, hρ1, ?_⟩
  intro x hx hxU hcurr y hy2 hyd
  let P := X.baseRooms.presentation ν hν
  have hpsucc := sep_pointAt_succ_sub_le P j x (by positivity : 0 ≤ ρ / 4) hcurr
  have hy0d : ∀ t : Fin (Q + 2 * m + 2), ‖y.1 t - (P.pointAt j x).1 t‖ ≤ 5 / 4 * ρ := by
    intro t
    have h1 := norm_add_le (y.1 t - (P.pointAt (j + 1) x).1 t)
      ((P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t)
    rw [sub_add_sub_cancel] at h1
    linarith [hyd t, hpsucc t]
  have hy2_0 : y.2 = (P.pointAt j x).2 := by
    rw [hy2]
    rfl
  have hroom : P.pointAt j x ∈ mixedSepRoom G X.baseData c₀ Q rν := hx.2
  obtain ⟨hL, hH, hd⟩ := hmot (P.pointAt j x) y (5 / 4 * ρ)
    (by positivity) (by linarith) hy2_0
    (hroom.2.2.1.le.trans (by norm_num))
    (hroom.2.2.2.1.le.trans (by norm_num))
    (hroom.2.2.2.2.1.le.trans (by linarith))
    hy0d
    ((hK₀ _ hxU).trans (le_abs_self _))
    ((hKH _ hxU).trans (le_abs_self _))
    hCρ
  have hC16 : C * (5 / 4 * ρ) ≤ 1 / 16 := hCρ.trans (min_le_left _ _)
  have hCr4 : C * (5 / 4 * ρ) ≤ rν / 4 := hCρ.trans (min_le_right _ _)
  have hΘLy : ‖mixedSepThetaL X.baseData Q y‖ < 1 / 2 := by
    have := norm_sub_norm_le (mixedSepThetaL X.baseData Q y)
      (mixedSepThetaL X.baseData Q (P.pointAt j x))
    linarith [hroom.2.2.1]
  have hΘHy : ‖mixedSepThetaH X.baseData c₀ Q y‖ < 1 / 2 := by
    have := norm_sub_norm_le (mixedSepThetaH X.baseData c₀ Q y)
      (mixedSepThetaH X.baseData c₀ Q (P.pointAt j x))
    linarith [hroom.2.2.2.1]
  have hδy : ‖mixedSepDelta X.baseData c₀ Q y‖ < 2 * rν := by
    have := norm_sub_norm_le (mixedSepDelta X.baseData c₀ Q y)
      (mixedSepDelta X.baseData c₀ Q (P.pointAt j x))
    linarith [hroom.2.2.2.2.1]
  let tQ : Fin (Q + 2 * m + 2) := ⟨Q, by omega⟩
  have hQy : ‖y.1 tQ‖ < 2 * rν := by
    have h1 := norm_add_le (y.1 tQ - (P.pointAt j x).1 tQ) ((P.pointAt j x).1 tQ)
    rw [sub_add_cancel] at h1
    linarith [hy0d tQ, hroom.2.2.2.2.2]
  have hwide : y ∈ mixedSepWideRoom G X.baseData c₀ Q rν := by
    refine ⟨?_, ?_, hΘLy, hΘHy, hδy, hQy⟩
    · rw [hy2_0]; exact hroom.1
    · rw [hy2_0]
      rcases hroom.2.1 with ⟨hb1, hb2, hb3, hb4⟩
      refine ⟨lt_of_lt_of_le hb1 (by nlinarith [(mixedTreeSize G).amplitude_positive]),
        lt_of_lt_of_le hb2 (by nlinarith [(mixedTreeSize G).amplitude_positive]),
        lt_of_lt_of_le hb3 (by nlinarith [(mixedTreeSize G).input_positive]),
        lt_of_lt_of_le hb4 (by nlinarith [(mixedTreeSize G).parameter_positive])⟩
  have hslots : ∀ t : Fin (Q + 2 * m + 2), t.val < Q → ‖y.1 t‖ ≤ 1 := by
    intro t ht
    have h0 := sep_pointAt_clockSlot X ν hν (j + 1) (Nat.lt_succ_of_lt hl) x t ht
    have hd1 := hyd t
    rw [h0, sub_zero] at hd1
    exact hd1.trans hρ1
  exact ⟨hwide, (hM₀ y hwide hslots).trans (le_max_left _ _)⟩

/-- **Ball-restricted `MixedSeparatedChart.later_bound`.**
On the inner chart ball `Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius)`,
`MixedSeparatedChart.later_bound` holds unconditionally. -/
theorem later_bound_of_ball (X : MixedSeparatedChart G c₀ word A) :
    ∀ ν (hν : 0 ≤ ν) (j : ℕ), (mixedLeadNode A).val < j → ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ x ∈ (X.baseRooms.presentation ν hν).extractDomain j,
        complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) →
        (∀ t, (X.baseRooms.presentation ν hν).Early (j + 1) t →
          ¬ (X.baseRooms.presentation ν hν).Early j t →
          ‖(X.baseRooms.presentation ν hν).argument t x‖ ≤ ρ / 4) →
        ∀ y : (Fin (X.baseRooms.presentation ν hν).count → ℂ) × ComplexSpace n,
          y.2 = ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).2 →
          (∀ t, ‖y.1 t - ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).1 t‖ ≤ ρ) →
          y ∈ mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) ∧
            ‖(X.baseRooms.presentation ν hν).value y‖ ≤ M := by
  have hinside : ∀ i : Fin 2, Metric.ball (fun j => (b j : ℂ)) (2 * (2 * X.radius)) ⊆
      (X.baseData.clock i).domain := by
    intro i w hw
    have h := X.ball_inside (by rw [show 4 * X.radius = 2 * (2 * X.radius) by ring]; exact hw)
    fin_cases i
    · exact h.1.1.2
    · exact h.1.2
  obtain ⟨K0, hK0⟩ := exists_bound_of_ball_inside (X.baseData.clock 0).analytic
    (by linarith [X.radius_pos]) (hinside 0)
  obtain ⟨K1, hK1⟩ := exists_bound_of_ball_inside (X.baseData.clock 1).analytic
    (by linarith [X.radius_pos]) (hinside 1)
  have hsub : Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) ⊆
      Metric.ball (fun j => (b j : ℂ)) (3 / 2 * (2 * X.radius)) :=
    Metric.ball_subset_ball (by linarith [X.radius_pos])
  refine later_bound_of_clock_detuning_bound X
    (K₀ := |K0|) (K_H := |K1| + |c₀| * |K0|)
    (fun w hw => (hK0 w (hsub hw)).trans (le_abs_self _))
    (fun w hw => ?_)
  unfold mixedSepDetuningOrdinary
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add ((hK1 w (hsub hw)).trans (le_abs_self _))
    (mul_le_mul_of_nonneg_left ((hK0 w (hsub hw)).trans (le_abs_self _)) (abs_nonneg _))

/-- **`MixedSeparatedChart.later_bound` on `restrictBall X.radius`.**
When `x` is restricted to `((X.baseRooms.presentation ν hν).restrictBall X.radius X.radius_pos).extractDomain j`
(matching `X.prefix_ball`), `later_bound` holds unconditionally. -/
theorem later_bound_restrictBall (X : MixedSeparatedChart G c₀ word A) :
    ∀ ν (hν : 0 ≤ ν) (j : ℕ), (mixedLeadNode A).val < j → ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ x ∈ ((X.baseRooms.presentation ν hν).restrictBall X.radius X.radius_pos).extractDomain j,
        (∀ t, (X.baseRooms.presentation ν hν).Early (j + 1) t →
          ¬ (X.baseRooms.presentation ν hν).Early j t →
          ‖(X.baseRooms.presentation ν hν).argument t x‖ ≤ ρ / 4) →
        ∀ y : (Fin (X.baseRooms.presentation ν hν).count → ℂ) × ComplexSpace n,
          y.2 = ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).2 →
          (∀ t, ‖y.1 t - ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).1 t‖ ≤ ρ) →
          y ∈ mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) ∧
            ‖(X.baseRooms.presentation ν hν).value y‖ ≤ M := by
  intro ν hν j hl
  obtain ⟨ρ, M, hρ0, hρ1, hball⟩ := later_bound_of_ball X ν hν j hl
  refine ⟨ρ, M, hρ0, hρ1, fun x hx hcurr y hy2 hyd => ?_⟩
  have hsub : Metric.ball (fun i => (b i : ℂ)) X.radius ⊆
      Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) :=
    Metric.ball_subset_ball (by linarith [X.radius_pos])
  exact hball x ⟨hx.1.1, hx.2.1⟩ (hsub hx.1.2) hcurr y hy2 hyd

end Hilbert16.MixedLayers.SeparatedFieldsLaterBoundDiagnostic
