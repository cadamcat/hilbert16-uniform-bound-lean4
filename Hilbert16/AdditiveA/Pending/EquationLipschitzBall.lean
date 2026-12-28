import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # Lipschitz bounds of the principal equation on smaller state disks -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Metric

variable {S : AdditiveASpec}

/- Proof sketch. `f u = S.field.value (principalArguments S q Q w χ η u)` is analytic on
`ball 0 S.stateRadius` (`S.field.analytic`, points in the domain by `S.larger_room` with `hX`,
`hη`) and bounded by `S.field.bound`. For `‖u‖ ≤ r` the closed disk of radius
`ρ = (S.stateRadius - r) / 2` about `u` lies in that ball, so the Cauchy estimate
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) gives `‖f' u‖ ≤ bound / ρ`; the closed
ball of radius `r` is convex (`Convex.norm_image_sub_le_of_norm_deriv_le`). The linear part
contributes `‖1 + δ q / w‖ ‖v - v'‖` (`‖(S.sign : ℂ)‖ = 1`). -/
/-- On a state disk of radius `r < S.stateRadius` the principal equation is
Lipschitz in the state. Source: `06-additive.tex:28–61`. -/
theorem principalEquation_lipschitz_ball {q Q δ w : ℂ} {χ : ComplexSpace S.slow.count}
    {η : ComplexSpace S.ordinaryDimension} (hw : w ≠ 0)
    (hX : ‖principalSlowProfiles S q Q w χ‖ < S.profileRadius)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < S.stateRadius) (v v' : ℂ) (hv : ‖v‖ ≤ r) (hv' : ‖v'‖ ≤ r) :
    ‖principalEquation S q Q δ χ η w v - principalEquation S q Q δ χ η w v'‖ ≤
      (‖1 + δ * q / w‖ + 2 * S.field.bound / ((S.stateRadius - r) * ‖w‖)) * ‖v - v'‖ := by
  by_cases hrz : r = 0
  · subst r
    have hv0 : v = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm hv (norm_nonneg _)
    have hv'0 : v' = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm hv' (norm_nonneg _)
    subst v
    subst v'
    simp
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    let ρ : ℝ := (S.stateRadius - r) / 2
    let C : ℝ := 2 * S.field.bound / (S.stateRadius - r)
    let ψ : ℂ → ℂ := fun u => S.field.value (principalArguments S q Q w χ η u)
    have hρ : 0 < ρ := by
      dsimp [ρ]
      linarith
    have hψ_an : ∀ u ∈ ball (0 : ℂ) S.stateRadius, AnalyticAt ℂ ψ u := by
      intro u hu
      rw [mem_ball_zero_iff] at hu
      let m : ℂ → ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
        fun u => Fin.append (Fin.append (principalSlowProfiles S q Q w χ) (fun _ : Fin 1 => u)) η
      have hdom : m u ∈ S.field.domain := by
        exact S.larger_room (principalSlowProfiles S q Q w χ) u η hX hu hη
      have hfield : AnalyticAt ℂ S.field.value (m u) := S.field.analytic (m u) hdom
      have h1 : AnalyticAt ℂ (fun _ : ℂ => principalSlowProfiles S q Q w χ) u := analyticAt_const
      have h2 : AnalyticAt ℂ (fun u : ℂ => (fun _ : Fin 1 => u)) u := by
        apply analyticAt_pi_iff.mpr
        intro _
        exact analyticAt_id
      have h3 : AnalyticAt ℂ
          (fun u => Fin.append (principalSlowProfiles S q Q w χ) (fun _ : Fin 1 => u)) u := by
        apply analyticAt_pi_iff.mpr
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp h1) j
        · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp h2) j
      have h4 : AnalyticAt ℂ (fun _ : ℂ => η) u := analyticAt_const
      have hm : AnalyticAt ℂ m u := by
        apply analyticAt_pi_iff.mpr
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp h3) j
        · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp h4) j
      have hcomp : AnalyticAt ℂ (fun u => S.field.value (m u)) u := hfield.comp hm
      simpa [ψ, principalArguments, m] using hcomp
    have hψ_diff : ∀ u ∈ ball (0 : ℂ) S.stateRadius, DifferentiableAt ℂ ψ u :=
      fun u hu => (hψ_an u hu).differentiableAt
    have hψ_deriv_an : ∀ u ∈ ball (0 : ℂ) S.stateRadius, AnalyticAt ℂ (deriv ψ) u :=
      fun u hu => (hψ_an u hu).deriv
    have hψ_deriv_cont : ContinuousOn (fun u => ‖deriv ψ u‖) (ball 0 S.stateRadius) := by
      intro u hu
      exact (continuous_norm.continuousAt.comp (hψ_deriv_an u hu).continuousAt).continuousWithinAt
    have hψ_bound : ∀ u ∈ ball (0 : ℂ) S.stateRadius, ‖ψ u‖ ≤ S.field.bound := by
      intro u hu
      rw [mem_ball_zero_iff] at hu
      exact S.field.bounded _ (S.larger_room (principalSlowProfiles S q Q w χ) u η hX hu hη)
    have hsub : ∀ z ∈ closedBall (0 : ℂ) r, closedBall z ρ ⊆ ball (0 : ℂ) S.stateRadius := by
      intro z hz u hu
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_closedBall] at hu
      rw [mem_ball_zero_iff]
      calc
        ‖u‖ = dist u 0 := (dist_zero_right _).symm
        _ ≤ dist u z + dist z 0 := dist_triangle _ _ _
        _ ≤ ρ + r := add_le_add hu (by simpa [dist_zero_right] using hz)
        _ < S.stateRadius := by
          dsimp [ρ]
          linarith
    have hderiv_cl : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv ψ z‖ ≤ C := by
      intro z hz
      have hd : DiffContOnCl ℂ ψ (ball z ρ) := by
        have hdiff_on : DifferentiableOn ℂ ψ (ball 0 S.stateRadius) := by
          intro u hu
          exact (hψ_diff u hu).differentiableWithinAt
        have hclosure : closure (ball z ρ) ⊆ ball (0 : ℂ) S.stateRadius := by
          rw [closure_ball _ hρ.ne']
          exact hsub z hz
        exact (hdiff_on.mono hclosure).diffContOnCl
      have hsphere : ∀ u ∈ sphere z ρ, ‖ψ u‖ ≤ S.field.bound := by
        intro u hu
        exact hψ_bound u (hsub z hz (sphere_subset_closedBall hu))
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd hsphere
      have hC : S.field.bound / ρ = C := by
        dsimp [ρ, C]
        have hden : S.stateRadius - r ≠ 0 := ne_of_gt (sub_pos.mpr hr)
        field_simp [hden]
      calc
        ‖deriv ψ z‖ ≤ S.field.bound / ρ := hcauchy
        _ = C := hC
    have hdiff_cl : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ ψ z := by
      intro z hz
      have hcenter : z ∈ closedBall z ρ := by
        rw [mem_closedBall]
        simp [dist_self, hρ.le]
      exact hψ_diff z (hsub z hz hcenter)
    have hv_mem : v ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]
      exact hv
    have hv'_mem : v' ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]
      exact hv'
    have hconv : Convex ℝ (closedBall (0 : ℂ) r) := convex_closedBall 0 r
    have hfield_lip : ‖ψ v - ψ v'‖ ≤ C * ‖v - v'‖ :=
      hconv.norm_image_sub_le_of_norm_deriv_le hdiff_cl hderiv_cl hv'_mem hv_mem
    have hsign : ‖(S.sign : ℂ)‖ = 1 := by
      rcases S.sign_choice with h | h <;> simp [h]
    have hlineardiff :
        (S.sign : ℂ) * (1 + δ * q / w) * v -
            (S.sign : ℂ) * (1 + δ * q / w) * v' =
          (S.sign : ℂ) * (1 + δ * q / w) * (v - v') := by
      ring
    have hlinear_factored :
        ‖(S.sign : ℂ) * (1 + δ * q / w) * (v - v')‖ =
          ‖1 + δ * q / w‖ * ‖v - v'‖ := by
      calc
        _ = ‖(S.sign : ℂ)‖ * ‖1 + δ * q / w‖ * ‖v - v'‖ := by rw [norm_mul, norm_mul]
        _ = ‖1 + δ * q / w‖ * ‖v - v'‖ := by rw [hsign]; ring
    have hlinear :
        ‖(S.sign : ℂ) * (1 + δ * q / w) * v -
            (S.sign : ℂ) * (1 + δ * q / w) * v'‖ =
          ‖1 + δ * q / w‖ * ‖v - v'‖ := by
      rw [hlineardiff, hlinear_factored]
    have hden : S.stateRadius - r ≠ 0 := ne_of_gt (sub_pos.mpr hr)
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hcoeff : C / ‖w‖ = 2 * S.field.bound / ((S.stateRadius - r) * ‖w‖) := by
      dsimp [C]
      field_simp [hden, ne_of_gt hwpos]
    have hfieldpart :
        ‖(ψ v - ψ v') / w‖ ≤
          (2 * S.field.bound / ((S.stateRadius - r) * ‖w‖)) * ‖v - v'‖ := by
      rw [norm_div]
      calc
        ‖ψ v - ψ v'‖ / ‖w‖ ≤ (C * ‖v - v'‖) / ‖w‖ :=
          div_le_div_of_nonneg_right hfield_lip (norm_nonneg _)
        _ = C / ‖w‖ * ‖v - v'‖ := by field_simp [ne_of_gt hwpos]
        _ = (2 * S.field.bound / ((S.stateRadius - r) * ‖w‖)) * ‖v - v'‖ := by rw [hcoeff]
    have hdecomp :
        principalEquation S q Q δ χ η w v - principalEquation S q Q δ χ η w v' =
          ((S.sign : ℂ) * (1 + δ * q / w) * v -
            (S.sign : ℂ) * (1 + δ * q / w) * v') + (ψ v - ψ v') / w := by
      simp [principalEquation, ψ, principalArguments]
      ring
    calc
      ‖principalEquation S q Q δ χ η w v - principalEquation S q Q δ χ η w v'‖ =
          ‖((S.sign : ℂ) * (1 + δ * q / w) * v -
            (S.sign : ℂ) * (1 + δ * q / w) * v') + (ψ v - ψ v') / w‖ := by rw [hdecomp]
      _ ≤ ‖(S.sign : ℂ) * (1 + δ * q / w) * v -
            (S.sign : ℂ) * (1 + δ * q / w) * v'‖ + ‖(ψ v - ψ v') / w‖ := norm_add_le _ _
      _ ≤ ‖1 + δ * q / w‖ * ‖v - v'‖ +
          (2 * S.field.bound / ((S.stateRadius - r) * ‖w‖)) * ‖v - v'‖ :=
            add_le_add (le_of_eq hlinear) hfieldpart
      _ = (‖1 + δ * q / w‖ + 2 * S.field.bound / ((S.stateRadius - r) * ‖w‖)) *
          ‖v - v'‖ := by ring

end Hilbert16.AdditiveA
