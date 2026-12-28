import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Stable.PassageFields
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Estimates for the forcing of a stable passage
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch (`07-regular.tex:41–45`; model `rectField_lipschitz`, `OneRateLayers/Pending/RectFieldLipschitz.lean`).
For `σ ∈ [0, 1]`, `‖v‖ < S.stateRadius` and `‖η - complexify S.parameterCenter‖ < S.parameterRadius` the point
`Fin.append (Fin.append (fun _ => (σ : ℂ)) (fun _ => v)) η` lies in `S.field.domain` (`S.larger_room` with `r = σ`,
`‖(σ : ℂ) - σ‖ = 0 < S.timeSlack`). (1) Analyticity: `S.field.analytic` composed with the map
`x ↦ Fin.append (Fin.append (const σ) (const x.2)) x.1.2.2`, which is affine in `x` (a continuous linear map plus a
constant; `Fin.append` of coordinates). (2) Continuity: `S.field.analytic.continuousOn` composed with the continuous map
`x ↦ Fin.append (Fin.append (const (x.2.1 : ℂ)) (const x.2.2)) x.1.2.2` (`ContinuousOn.comp`, maps-to from the room).
(3) Bound: `S.field.bounded`. (4) Lipschitz: for `‖v‖ < S.stateRadius / 2`, `closedBall v (S.stateRadius / 4)` lies in
`ball 0 S.stateRadius`, where `z ↦ stableForcing S σ z η` is differentiable and bounded by `S.field.bound`; Cauchy's
estimate (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) gives `‖deriv‖ ≤ 4 * S.field.bound / S.stateRadius`;
conclude on the convex ball `ball 0 (S.stateRadius / 2)` by `Convex.norm_image_sub_le_of_norm_deriv_le`. -/
/-- The forcing of a stable passage is holomorphic and continuous on the parameter room and the state disk, bounded by
the field bound, and Lipschitz on the half state disk with constant `4 ‖g‖ / stateRadius`. -/
private lemma stableForcing_argument_mem_domain (S : StableSpec) {σ : ℝ} {v : ℂ}
    {η : ComplexSpace S.ordinaryDimension} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hv : ‖v‖ < S.stateRadius)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) :
    Fin.append (Fin.append (fun _ : Fin 1 => (σ : ℂ)) (fun _ : Fin 1 => v)) η ∈ S.field.domain := by
  apply S.larger_room (σ : ℂ) v η
  · exact ⟨σ, hσ, by simp [S.timeSlack_positive]⟩
  · exact hv
  · exact hη

private lemma stableForcing_analyticAt (S : StableSpec) {σ : ℝ} {z : ℂ}
    {η : ComplexSpace S.ordinaryDimension} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hz : ‖z‖ < S.stateRadius)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) :
    AnalyticAt ℂ (fun u : ℂ => stableForcing S σ u η) z := by
  have hleft : AnalyticAt ℂ
      (fun u : ℂ => fun _ : Fin 1 => (σ : ℂ)) z := analyticAt_const
  have hstate : AnalyticAt ℂ (fun u : ℂ => fun _ : Fin 1 => u) z := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    exact analyticAt_id
  have hfirst : AnalyticAt ℂ
      (fun u : ℂ => Fin.append (fun _ : Fin 1 => (σ : ℂ)) (fun _ : Fin 1 => u)) z := by
    apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hleft) j
    · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hstate) j
  have heta : AnalyticAt ℂ (fun _ : ℂ => η) z := analyticAt_const
  have hargs : AnalyticAt ℂ
      (fun u : ℂ => Fin.append
        (Fin.append (fun _ : Fin 1 => (σ : ℂ)) (fun _ : Fin 1 => u)) η) z := by
    apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hfirst) j
    · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp heta) j
  let m : ℂ → ComplexSpace (1 + 1 + S.ordinaryDimension) := fun u =>
    Fin.append (Fin.append (fun _ : Fin 1 => (σ : ℂ)) (fun _ : Fin 1 => u)) η
  have hfield : AnalyticAt ℂ S.field.value (m z) :=
    S.field.analytic _ (stableForcing_argument_mem_domain S hσ hz hη)
  have hcomp : AnalyticAt ℂ (fun u => S.field.value (m u)) z :=
    AnalyticAt.comp (g := S.field.value) (f := m) hfield hargs
  simpa [stableForcing, m] using hcomp

private lemma stableForcing_joint_analyticAt (S : StableSpec) (σ : ℝ)
    (p : ℂ × StableBoundedPoint S) (v : ℂ) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hp : ‖p.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    (hv : ‖v‖ < S.stateRadius / 2) :
    AnalyticAt ℂ
      (fun x : (ℂ × StableBoundedPoint S) × ℂ => stableForcing S σ x.2 x.1.2.2)
      (p, v) := by
  let X := (ℂ × StableBoundedPoint S) × ℂ
  have hleft : AnalyticAt ℂ (fun _ : X => fun _ : Fin 1 => (σ : ℂ)) (p, v) :=
    analyticAt_const
  have hstate : AnalyticAt ℂ (fun x : X => fun _ : Fin 1 => x.2) (p, v) := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    exact analyticAt_snd
  have hfirst : AnalyticAt ℂ
      (fun x : X => Fin.append (fun _ : Fin 1 => (σ : ℂ)) (fun _ : Fin 1 => x.2)) (p, v) := by
    apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hleft) j
    · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hstate) j
  have hfst : AnalyticAt ℂ (fun x : X => x.1) (p, v) := by
    simpa only [Function.comp_def] using (analyticAt_fst : AnalyticAt ℂ Prod.fst (p, v))
  have hparam1 : AnalyticAt ℂ (fun x : X => x.1.2) (p, v) := by
    simpa only [Function.comp_def] using (analyticAt_snd.comp hfst)
  have hparam : AnalyticAt ℂ (fun x : X => x.1.2.2) (p, v) := by
    simpa only [Function.comp_def] using (analyticAt_snd.comp hparam1)
  let m : X → ComplexSpace (1 + 1 + S.ordinaryDimension) := fun x =>
    Fin.append (Fin.append (fun _ : Fin 1 => (σ : ℂ)) (fun _ : Fin 1 => x.2)) x.1.2.2
  have hargs : AnalyticAt ℂ m (p, v) := by
    apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hfirst) j
    · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hparam) j
  have hstate' : ‖v‖ < S.stateRadius := by linarith [S.stateRadius_positive]
  have hdom := stableForcing_argument_mem_domain S hσ hstate' hp
  have hfield : AnalyticAt ℂ S.field.value (m (p, v)) := by
    change AnalyticAt ℂ S.field.value
      (Fin.append (Fin.append (fun _ : Fin 1 => (σ : ℂ)) (fun _ : Fin 1 => v)) p.2.2)
    exact S.field.analytic _ hdom
  have hcomp : AnalyticAt ℂ (fun x => S.field.value (m x)) (p, v) :=
    AnalyticAt.comp (g := S.field.value) (f := m) hfield hargs
  simpa [stableForcing, X, m] using hcomp

theorem stableForcing_estimates (S : StableSpec) {U : Set (ℂ × StableBoundedPoint S)}
    (hU : ∀ p ∈ U, ‖p.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) :
    (∀ σ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ
      (fun x : (ℂ × StableBoundedPoint S) × ℂ => stableForcing S σ x.2 x.1.2.2)
      (U ×ˢ Metric.ball 0 (S.stateRadius / 2))) ∧
    ContinuousOn (fun x : (ℂ × StableBoundedPoint S) × ℝ × ℂ => stableForcing S x.2.1 x.2.2 x.1.2.2)
      (U ×ˢ (Icc 0 1 ×ˢ Metric.ball 0 (S.stateRadius / 2))) ∧
    (∀ p ∈ U, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ v ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2),
      ‖stableForcing S σ v p.2.2‖ ≤ S.field.bound) ∧
    (∀ p ∈ U, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ v ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2),
      ∀ v' ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2),
      ‖stableForcing S σ v p.2.2 - stableForcing S σ v' p.2.2‖ ≤
        4 * S.field.bound / S.stateRadius * ‖v - v'‖) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ hσ
    intro x hx
    rcases hx with ⟨hxU, hxv⟩
    exact stableForcing_joint_analyticAt S σ x.1 x.2 hσ
      (hU x.1 hxU) (by
        rw [mem_ball_zero_iff] at hxv
        exact lt_of_lt_of_le hxv (by linarith [S.stateRadius_positive]))
  · have hm : Continuous
        (fun x : (ℂ × StableBoundedPoint S) × (ℝ × ℂ) =>
          Fin.append (Fin.append (fun _ : Fin 1 => (x.2.1 : ℂ))
            (fun _ : Fin 1 => x.2.2)) x.1.2.2) := by
      have htime : Continuous (fun x : (ℂ × StableBoundedPoint S) × (ℝ × ℂ) =>
          fun _ : Fin 1 => (x.2.1 : ℂ)) := by
        apply continuous_pi
        intro i
        fin_cases i
        exact Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)
      have hstate : Continuous (fun x : (ℂ × StableBoundedPoint S) × (ℝ × ℂ) =>
          fun _ : Fin 1 => x.2.2) := by
        apply continuous_pi
        intro i
        fin_cases i
        exact continuous_snd.comp continuous_snd
      have hfirst : Continuous (fun x : (ℂ × StableBoundedPoint S) × (ℝ × ℂ) =>
          Fin.append (fun _ : Fin 1 => (x.2.1 : ℂ)) (fun _ : Fin 1 => x.2.2)) := by
        apply continuous_pi
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa only [Fin.append_left, Function.comp_def] using (continuous_apply j).comp htime
        · simpa only [Fin.append_right, Function.comp_def] using (continuous_apply j).comp hstate
      have hparam : Continuous
          (fun x : (ℂ × StableBoundedPoint S) × (ℝ × ℂ) => x.1.2.2) :=
        (by simpa only [Function.comp_def] using
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))
      apply continuous_pi
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left, Function.comp_def] using (continuous_apply j).comp hfirst
      · simpa only [Fin.append_right, Function.comp_def] using (continuous_apply j).comp hparam
    have hmaps : ∀ x ∈ U ×ˢ (Icc (0 : ℝ) 1 ×ˢ Metric.ball 0 (S.stateRadius / 2)),
        (Fin.append (Fin.append (fun _ : Fin 1 => (x.2.1 : ℂ))
          (fun _ : Fin 1 => x.2.2)) x.1.2.2) ∈ S.field.domain := by
      intro x hx
      rcases hx with ⟨hp, hsigma, hv⟩
      exact stableForcing_argument_mem_domain S hsigma
        (by rw [mem_ball_zero_iff] at hv; linarith [S.stateRadius_positive]) (hU x.1 hp)
    have hcont : ContinuousOn S.field.value S.field.domain := S.field.analytic.continuousOn
    intro x hx
    have hcomp := hcont.comp (f := fun x : (ℂ × StableBoundedPoint S) × (ℝ × ℂ) =>
      Fin.append (Fin.append (fun _ : Fin 1 => (x.2.1 : ℂ)) (fun _ : Fin 1 => x.2.2))
        x.1.2.2) hm.continuousOn hmaps
    change ContinuousWithinAt
      (fun x : (ℂ × StableBoundedPoint S) × (ℝ × ℂ) =>
        S.field.value (Fin.append (Fin.append (fun _ : Fin 1 => (x.2.1 : ℂ))
          (fun _ : Fin 1 => x.2.2)) x.1.2.2))
      (U ×ˢ (Icc 0 1 ×ˢ Metric.ball 0 (S.stateRadius / 2))) x
    simpa only [Function.comp_def, stableForcing] using hcomp x hx
  · intro p hp σ hσ v hv
    have hv' : ‖v‖ < S.stateRadius := by
      rw [mem_ball_zero_iff] at hv
      linarith [S.stateRadius_positive]
    exact S.field.bounded _ (stableForcing_argument_mem_domain S hσ hv' (hU p hp))
  · intro p hp σ hσ v hv v' hv'
    let ψ : ℂ → ℂ := fun z => stableForcing S σ z p.2.2
    let δ : ℝ := S.stateRadius / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith [S.stateRadius_positive]
    have hdiff : ∀ z ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2),
        DifferentiableAt ℂ ψ z := by
      intro z hz
      have hz' : ‖z‖ < S.stateRadius := by
        rw [mem_ball_zero_iff] at hz
        linarith [S.stateRadius_positive]
      exact (stableForcing_analyticAt S hσ hz' (hU p hp)).differentiableAt
    have hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) (S.stateRadius / 2),
        Metric.closedBall z δ ⊆ Metric.ball (0 : ℂ) S.stateRadius := by
      intro z hz u hu
      rw [mem_closedBall_zero_iff] at hz
      rw [Metric.mem_closedBall] at hu
      rw [mem_ball_zero_iff]
      calc
        ‖u‖ = dist u 0 := (dist_zero_right _).symm
        _ ≤ dist u z + dist z 0 := dist_triangle _ _ _
        _ ≤ δ + S.stateRadius / 2 := add_le_add hu (by simpa [dist_zero_right] using hz)
        _ < S.stateRadius := by dsimp [δ]; linarith [S.stateRadius_positive]
    have hder : ∀ z ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2),
        ‖deriv ψ z‖ ≤ 4 * S.field.bound / S.stateRadius := by
      intro z hz
      have hzcl : z ∈ Metric.closedBall (0 : ℂ) (S.stateRadius / 2) :=
        Metric.ball_subset_closedBall hz
      have hsubz : Metric.closedBall z δ ⊆ Metric.ball (0 : ℂ) S.stateRadius := hsub z hzcl
      have hdo : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) S.stateRadius) := by
        intro w hw
        have hw' : ‖w‖ < S.stateRadius := mem_ball_zero_iff.mp hw
        exact (stableForcing_analyticAt S hσ hw' (hU p hp)).differentiableAt.differentiableWithinAt
      have hdc : DiffContOnCl ℂ ψ (Metric.ball z δ) := by
        have hclosure : closure (Metric.ball z δ) ⊆ Metric.ball (0 : ℂ) S.stateRadius := by
          rw [closure_ball _ hδ.ne']
          exact hsubz
        exact (hdo.mono hclosure).diffContOnCl
      have hsphere : ∀ w ∈ Metric.sphere z δ, ‖ψ w‖ ≤ S.field.bound := by
        intro w hw
        have hw' : w ∈ Metric.closedBall z δ := Metric.sphere_subset_closedBall hw
        have hwR : ‖w‖ < S.stateRadius := mem_ball_zero_iff.mp (hsubz hw')
        exact S.field.bounded _ (stableForcing_argument_mem_domain S hσ hwR (hU p hp))
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc hsphere
      calc
        ‖deriv ψ z‖ ≤ S.field.bound / δ := hcauchy
        _ = 4 * S.field.bound / S.stateRadius := by
          dsimp [δ]
          field_simp [ne_of_gt S.stateRadius_positive]
    exact (convex_ball (0 : ℂ) (S.stateRadius / 2)).norm_image_sub_le_of_norm_deriv_le
      hdiff hder hv' hv

end Hilbert16.OneRateLayers
