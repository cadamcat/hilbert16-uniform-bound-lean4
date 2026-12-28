import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # Size and state-Lipschitz bound of the additive field near zero profiles -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint

private theorem analyticAt_finAppend {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {m n : ℕ} {f : V → ComplexSpace m} {g : V → ComplexSpace n}
    {x : V} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private lemma field_profile_first_bound (S : AdditiveASpec) (X : ComplexSpace S.slow.count)
    (v : ℂ) (η : ComplexSpace S.ordinaryDimension) (hX : ‖X‖ < S.profileRadius)
    (hv : ‖v‖ < S.stateRadius)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) :
    ‖S.field.value (Fin.append (Fin.append X (fun _ : Fin 1 => v)) η)‖ ≤
        S.field.bound * ‖X‖ / S.profileRadius := by
  let g : ComplexSpace S.slow.count → ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
    fun Y => Fin.append (Fin.append Y (fun _ : Fin 1 => v)) η
  let φ : ComplexSpace S.slow.count → ℂ := fun Y => S.field.value (g Y)
  have hg_dom : ∀ Y ∈ ball (0 : ComplexSpace S.slow.count) S.profileRadius, g Y ∈ S.field.domain := by
    intro Y hY
    rw [mem_ball_zero_iff] at hY
    exact S.larger_room Y v η hY hv hη
  have hφ0 : φ 0 = 0 := by
    change S.field.value (Fin.append (Fin.append 0 (fun _ : Fin 1 => v)) η) = 0
    exact S.zero_profiles v η hv hη
  have hg_an : ∀ Y, AnalyticAt ℂ g Y := by
    intro Y
    have h1 : AnalyticAt ℂ (fun Y : ComplexSpace S.slow.count => Y) Y := analyticAt_id
    have h2 : AnalyticAt ℂ (fun _ : ComplexSpace S.slow.count => (fun _ : Fin 1 => v)) Y := analyticAt_const
    have h3 : AnalyticAt ℂ (fun Y => Fin.append Y (fun _ : Fin 1 => v)) Y :=
      analyticAt_finAppend h1 h2
    have h4 : AnalyticAt ℂ (fun _ : ComplexSpace S.slow.count => η) Y := analyticAt_const
    exact analyticAt_finAppend h3 h4
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 S.profileRadius) := by
    intro Y hY
    have han_field : AnalyticAt ℂ S.field.value (g Y) :=
      S.field.analytic (g Y) (hg_dom Y hY)
    have han : AnalyticAt ℂ φ Y := han_field.comp (hg_an Y)
    exact han.differentiableAt.differentiableWithinAt
  have hmaps : MapsTo φ (ball 0 S.profileRadius) (closedBall (φ 0) S.field.bound) := by
    intro Y hY
    rw [hφ0, mem_closedBall_zero_iff]
    exact S.field.bounded (g Y) (hg_dom Y hY)
  have hX_ball : X ∈ ball (0 : ComplexSpace S.slow.count) S.profileRadius := by
    rw [mem_ball_zero_iff]
    exact hX
  have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφ_diff hmaps hX_ball
  rw [hφ0, dist_zero_right, dist_zero_right] at hschwarz
  calc ‖φ X‖ ≤ S.field.bound / S.profileRadius * ‖X‖ := hschwarz
    _ = S.field.bound * ‖X‖ / S.profileRadius := by ring

/- Proof sketch. Fix `v`, `η`. Put `φ Y := S.field.value (Fin.append (Fin.append Y (fun _ => v)) η)`
on `ball 0 S.profileRadius ⊆ ComplexSpace S.slow.count`; it is analytic there (compose
`S.field.analytic` with the affine map `Y ↦ Fin.append …`, the image lies in the domain
by `S.larger_room`, with `‖v‖ < S.stateRadius`), `φ 0 = 0` by `S.zero_profiles`, and
`‖φ‖ ≤ S.field.bound` by `S.field.bounded`. The Schwarz lemma
`Complex.dist_le_div_mul_dist_of_mapsTo_ball` (center `0`, radii `S.profileRadius` and
`S.field.bound`) gives the first bound. For the second, `ψ u := value at state u` is
analytic on `ball 0 S.stateRadius` with `‖ψ u‖ ≤ B := bound * ‖X‖ / profileRadius`
(first part, valid for every `‖u‖ < stateRadius`). For `‖u‖ ≤ stateRadius / 2` the Cauchy
estimate on the circle of radius `stateRadius / 2` about `u`
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) gives `‖ψ' u‖ ≤ 2 B / stateRadius`;
the closed ball of radius `stateRadius / 2` is convex, so
`Convex.norm_image_sub_le_of_norm_deriv_le` gives the Lipschitz bound. -/
/-- The additive field vanishes at zero slow profiles, so it is of the order of
the profile size, and so is its state Lipschitz constant on half the state disk.
Source: `06-additive.tex:28–61`. -/
theorem field_profile_estimates (S : AdditiveASpec) (X : ComplexSpace S.slow.count)
    (v v' : ℂ) (η : ComplexSpace S.ordinaryDimension) (hX : ‖X‖ < S.profileRadius)
    (hv : ‖v‖ ≤ S.stateRadius / 2) (hv' : ‖v'‖ ≤ S.stateRadius / 2)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) :
    ‖S.field.value (Fin.append (Fin.append X (fun _ : Fin 1 => v)) η)‖ ≤
        S.field.bound * ‖X‖ / S.profileRadius ∧
      ‖S.field.value (Fin.append (Fin.append X (fun _ : Fin 1 => v)) η) -
          S.field.value (Fin.append (Fin.append X (fun _ : Fin 1 => v')) η)‖ ≤
        2 * S.field.bound * ‖X‖ / (S.profileRadius * S.stateRadius) * ‖v - v'‖ := by
  have hv_lt : ‖v‖ < S.stateRadius := calc
    ‖v‖ ≤ S.stateRadius / 2 := hv
    _ < S.stateRadius := half_lt_self S.stateRadius_positive
  refine ⟨field_profile_first_bound S X v η hX hv_lt hη, ?_⟩
  set B : ℝ := S.field.bound * ‖X‖ / S.profileRadius
  set C : ℝ := 2 * S.field.bound * ‖X‖ / (S.profileRadius * S.stateRadius)
  set R : ℝ := S.stateRadius / 2
  have hR : 0 < R := half_pos S.stateRadius_positive
  let ψ : ℂ → ℂ := fun u => S.field.value (Fin.append (Fin.append X (fun _ : Fin 1 => u)) η)
  have hψ_an : ∀ u ∈ ball (0 : ℂ) S.stateRadius, AnalyticAt ℂ ψ u := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    let m : ℂ → ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
      fun u => Fin.append (Fin.append X (fun _ : Fin 1 => u)) η
    have hdom : m u ∈ S.field.domain :=
      S.larger_room X u η hX hu hη
    have hfield : AnalyticAt ℂ S.field.value (m u) :=
      S.field.analytic (m u) hdom
    have h1 : AnalyticAt ℂ (fun _ : ℂ => X) u := analyticAt_const
    have h2 : AnalyticAt ℂ (fun u : ℂ => (fun _ : Fin 1 => u)) u := by
      apply analyticAt_pi_iff.mpr
      intro _
      exact analyticAt_id
    have h3 : AnalyticAt ℂ (fun u => Fin.append X (fun _ : Fin 1 => u)) u :=
      analyticAt_finAppend h1 h2
    have h4 : AnalyticAt ℂ (fun _ : ℂ => η) u := analyticAt_const
    have hmap : AnalyticAt ℂ m u :=
      analyticAt_finAppend h3 h4
    exact AnalyticAt.comp (f := m) hfield hmap
  have hψ_diff : ∀ u ∈ ball (0 : ℂ) S.stateRadius, DifferentiableAt ℂ ψ u :=
    fun u hu => (hψ_an u hu).differentiableAt
  have hψ_deriv_an : ∀ u ∈ ball (0 : ℂ) S.stateRadius, AnalyticAt ℂ (deriv ψ) u :=
    fun u hu => (hψ_an u hu).deriv
  have hψ_deriv_cont : ContinuousOn (fun u => ‖deriv ψ u‖) (ball (0 : ℂ) S.stateRadius) := by
    intro u hu
    exact (continuous_norm.continuousAt.comp (hψ_deriv_an u hu).continuousAt).continuousWithinAt
  have hψ_bound : ∀ u ∈ ball (0 : ℂ) S.stateRadius, ‖ψ u‖ ≤ B := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    exact field_profile_first_bound S X u η hX hu hη
  have hsub : ∀ u ∈ ball (0 : ℂ) R, closedBall u R ⊆ ball (0 : ℂ) S.stateRadius := by
    intro u hu w hw
    rw [mem_closedBall] at hw
    rw [mem_ball_zero_iff]
    have hu_dist : dist u 0 < R := by simpa [mem_ball_zero_iff] using hu
    calc ‖w‖ = dist w 0 := (dist_zero_right w).symm
      _ ≤ dist w u + dist u 0 := dist_triangle _ _ _
      _ < R + R := add_lt_add_of_le_of_lt hw hu_dist
      _ = S.stateRadius := add_halves S.stateRadius
  have hderiv_ball : ∀ u ∈ ball (0 : ℂ) R, ‖deriv ψ u‖ ≤ C := by
    intro u hu
    have hd : DiffContOnCl ℂ ψ (ball u R) := by
      have hdiff_on : DifferentiableOn ℂ ψ (ball 0 S.stateRadius) :=
        fun w hw => (hψ_diff w hw).differentiableWithinAt
      have hclosure : closure (ball u R) ⊆ ball 0 S.stateRadius := by
        rw [closure_ball _ hR.ne']
        exact hsub u hu
      exact (hdiff_on.mono hclosure).diffContOnCl
    have hsphere : ∀ w ∈ sphere u R, ‖ψ w‖ ≤ B := by
      intro w hw
      apply hψ_bound w
      apply hsub u hu
      exact sphere_subset_closedBall hw
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd hsphere
    have hBC : B / R = C := by
      dsimp [B, C, R]
      have hstate := S.stateRadius_positive.ne'
      have hprof := S.profileRadius_positive.ne'
      field_simp
    calc ‖deriv ψ u‖ ≤ B / R := hcauchy
      _ = C := hBC
  have hcl_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) S.stateRadius := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ ≤ R := hw
      _ < S.stateRadius := half_lt_self S.stateRadius_positive
  have hclosure_eq : closure (ball (0 : ℂ) R) = closedBall (0 : ℂ) R := closure_ball 0 hR.ne'
  have hderiv_cont_cl : ContinuousOn (fun u => ‖deriv ψ u‖) (closure (ball (0 : ℂ) R)) := by
    rw [hclosure_eq]
    exact hψ_deriv_cont.mono hcl_sub
  have hderiv_cl : ∀ u ∈ closedBall (0 : ℂ) R, ‖deriv ψ u‖ ≤ C := by
    rw [← hclosure_eq]
    exact fun u hu => le_on_closure hderiv_ball hderiv_cont_cl continuousOn_const hu
  have hconv : Convex ℝ (closedBall (0 : ℂ) R) := convex_closedBall 0 R
  have hv_mem : v ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff]
    exact hv
  have hv'_mem : v' ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff]
    exact hv'
  have hdiff_cl : ∀ u ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ ψ u := by
    intro u hu
    exact hψ_diff u (hcl_sub hu)
  have hlip := hconv.norm_image_sub_le_of_norm_deriv_le hdiff_cl hderiv_cl hv'_mem hv_mem
  exact hlip

end Hilbert16.AdditiveA
