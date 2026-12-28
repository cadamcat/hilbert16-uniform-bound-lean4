import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.PrimitiveModels
/-! # Lipschitz bound of the state slope -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem analyticAt_finAppend {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {m n : ℕ} {f : V → ComplexSpace m} {g : V → ComplexSpace n}
    {x : V} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) i
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) i

/- Proof sketch. `ψ = additiveAFieldValue … x` is analytic on the open disk of radius
`S.stateRadius` (`S.field.analytic` composed with the affine map `v ↦ arguments`, landing in
`S.field.domain` by `L.field_room`) and bounded by `S.field.bound` there (`S.field.bounded`).
Cauchy (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, circles of radius
`stateRadius / 4`, which stay in the disk of radius `3 stateRadius / 4`):
`‖ψ' ξ‖ ≤ 4 bound / stateRadius` for `‖ξ‖ ≤ stateRadius / 2`. Again Cauchy for `ψ'`
(analytic, `AnalyticOnNhd.deriv`) on circles of radius `stateRadius / 4` about points of
the closed disk of radius `stateRadius / 4`: `‖ψ'' v‖ ≤ 16 bound / stateRadius ^ 2`. Then
`Convex.norm_image_sub_le_of_norm_deriv_le` on the convex closed disk of radius
`stateRadius / 4` (`deriv ψ` has derivative `ψ''` there). -/
/-- The state slope is Lipschitz with constant `16 bound / stateRadius ^ 2` on
the quarter state disk. -/
theorem neighbor_slope_lipschitz {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (v v' : ℂ) (hv : ‖v‖ ≤ S.stateRadius / 4) (hv' : ‖v'‖ ≤ S.stateRadius / 4) :
    ‖additiveAStateSlope L.geometry S upper q R x v -
        additiveAStateSlope L.geometry S upper q R x v'‖ ≤
      16 * S.field.bound / S.stateRadius ^ 2 * ‖v - v'‖ := by
  let r : ℝ := S.stateRadius
  let δ : ℝ := r / 4
  let f : ℂ → ℂ := additiveAFieldValue L.geometry S upper q R x
  let g : ℂ → ℂ := deriv f
  let C₁ : ℝ := 4 * S.field.bound / r
  let C₂ : ℝ := 16 * S.field.bound / r ^ 2
  have hr : 0 < r := by dsimp [r]; exact S.stateRadius_positive
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hargs : ∀ z : ℂ,
      AnalyticAt ℂ (additiveAArguments L.geometry S upper q R x) z := by
    intro z
    have hprofiles : AnalyticAt ℂ
        (fun _ : ℂ => fun i : Fin S.slow.count =>
          lateralSlowProfiles L.geometry S.slow upper q R x (Fin.castAdd 1 i)) z :=
      analyticAt_const
    have hstate : AnalyticAt ℂ (fun y : ℂ => fun _ : Fin 1 => y) z := by
      apply AnalyticAt.pi
      intro i
      exact analyticAt_id
    have hordinary : AnalyticAt ℂ
        (fun _ : ℂ => fun i : Fin S.ordinaryDimension =>
          x.2.2 (Fin.natAdd (S.slow.count + 1) i)) z := analyticAt_const
    change AnalyticAt ℂ (fun y : ℂ => Fin.append
      (Fin.append
        (fun i : Fin S.slow.count =>
          lateralSlowProfiles L.geometry S.slow upper q R x (Fin.castAdd 1 i))
        (fun _ : Fin 1 => y))
      (fun i : Fin S.ordinaryDimension =>
        x.2.2 (Fin.natAdd (S.slow.count + 1) i))) z
    exact analyticAt_finAppend (analyticAt_finAppend hprofiles hstate) hordinary
  have hF : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r) := by
    intro z hz
    have hz' : ‖z‖ < S.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hroom := L.field_room upper q R x z hq hR hx hz'
    have hfield := S.field.analytic _ hroom
    change AnalyticAt ℂ
      (fun w : ℂ => S.field.value (additiveAArguments L.geometry S upper q R x w)) z
    exact hfield.comp (hargs z)
  have hbound : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ S.field.bound := by
    intro z hz
    have hz' : ‖z‖ < S.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    exact S.field.bounded _ (L.field_room upper q R x z hq hR hx hz')
  have hderiv : ∀ z : ℂ, ‖z‖ ≤ r / 2 → ‖deriv f z‖ ≤ C₁ := by
    intro z hz
    have hsub : closure (Metric.ball z δ) ⊆ Metric.ball (0 : ℂ) r := by
      rw [closure_ball _ hδ.ne']
      intro w hw
      have hwz : dist w z ≤ δ := by
        rw [Metric.mem_closedBall] at hw
        exact hw
      have hdist : dist z 0 ≤ r / 2 := by
        simpa [dist_zero_right] using hz
      have hw0 : dist w 0 < r := calc
        dist w 0 ≤ dist w z + dist z 0 := dist_triangle _ _ _
        _ ≤ δ + r / 2 := add_le_add hwz hdist
        _ < r := by dsimp [δ]; linarith
      simpa [Metric.mem_ball] using hw0
    have hdiffF : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r) := by
      intro w hw
      exact (hF w hw).differentiableAt.differentiableWithinAt
    have hd : DiffContOnCl ℂ f (Metric.ball z δ) := (hdiffF.mono hsub).diffContOnCl
    have hsphere : ∀ w ∈ Metric.sphere z δ, ‖f w‖ ≤ S.field.bound := by
      intro w hw
      apply hbound w
      apply hsub
      rw [closure_ball _ hδ.ne']
      exact Metric.sphere_subset_closedBall hw
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd hsphere
    have hcoeff : S.field.bound / δ = C₁ := by
      dsimp [δ, C₁]
      field_simp [ne_of_gt hr]
      <;> ring
    calc
      ‖deriv f z‖ ≤ S.field.bound / δ := hcauchy
      _ = C₁ := hcoeff
  have hG : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) r) := by
    exact hF.deriv
  have hsecond : ∀ z : ℂ, ‖z‖ ≤ r / 4 → ‖deriv g z‖ ≤ C₂ := by
    intro z hz
    have hsub : closure (Metric.ball z δ) ⊆ Metric.ball (0 : ℂ) r := by
      rw [closure_ball _ hδ.ne']
      intro w hw
      have hwz : dist w z ≤ δ := by
        rw [Metric.mem_closedBall] at hw
        exact hw
      have hdistz : dist z 0 ≤ r / 4 := by
        simpa [dist_zero_right] using hz
      have hw0 : dist w 0 < r := calc
        dist w 0 ≤ dist w z + dist z 0 := dist_triangle _ _ _
        _ ≤ δ + r / 4 := add_le_add hwz hdistz
        _ < r := by dsimp [δ]; linarith
      simpa [Metric.mem_ball] using hw0
    have hdiffG : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r) := by
      intro w hw
      exact (hG w hw).differentiableAt.differentiableWithinAt
    have hd : DiffContOnCl ℂ g (Metric.ball z δ) := (hdiffG.mono hsub).diffContOnCl
    have hsphere : ∀ w ∈ Metric.sphere z δ, ‖g w‖ ≤ C₁ := by
      intro w hw
      have hwclosed : w ∈ Metric.closedBall z δ := Metric.sphere_subset_closedBall hw
      have hwz : dist w z ≤ δ := by
        rw [Metric.mem_closedBall] at hwclosed
        exact hwclosed
      have hw0 : dist w 0 ≤ r / 2 := calc
        dist w 0 ≤ dist w z + dist z 0 := dist_triangle _ _ _
        _ ≤ δ + r / 4 := by
          apply add_le_add hwz
          simpa [dist_zero_right] using hz
        _ = r / 2 := by dsimp [δ]; ring
      have hwNorm : ‖w‖ ≤ r / 2 := by simpa [dist_zero_right] using hw0
      simpa [g] using hderiv w hwNorm
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd hsphere
    have hcoeff : C₁ / δ = C₂ := by
      dsimp [δ, C₁, C₂]
      field_simp [ne_of_gt hr]
      <;> ring
    calc
      ‖deriv g z‖ ≤ C₁ / δ := hcauchy
      _ = C₂ := hcoeff
  have hdiffG : ∀ z ∈ Metric.closedBall (0 : ℂ) (r / 4), DifferentiableAt ℂ g z := by
    intro z hz
    have hzNorm : ‖z‖ ≤ r / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hzball : z ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hzNorm, hr]
    exact (hG z hzball).differentiableAt
  have hvball : v ∈ Metric.closedBall (0 : ℂ) (r / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hv
  have hv'ball : v' ∈ Metric.closedBall (0 : ℂ) (r / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hv'
  have hLipschitz := (convex_closedBall (0 : ℂ) (r / 4)).norm_image_sub_le_of_norm_deriv_le
    hdiffG (fun z hz => hsecond z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
    hv'ball hvball
  have hconst : C₂ = 16 * S.field.bound / S.stateRadius ^ 2 := by
    dsimp [C₂, r]
  change ‖g v - g v'‖ ≤ 16 * S.field.bound / S.stateRadius ^ 2 * ‖v - v'‖
  simpa [g, hconst] using hLipschitz

end Hilbert16.AdditiveA
