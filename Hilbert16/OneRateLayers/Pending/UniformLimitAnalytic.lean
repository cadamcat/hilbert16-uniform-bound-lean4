import Hilbert16.AdditivePrimitives.PolydiscCauchy
/-!
# Uniform limits of analytic functions of several complex variables
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter

/- Proof sketch. Fix `x ∈ U` and `r > 0` with `closedBall x r ⊆ U`; put `f' k y = f k (x + y)`, `g' y = g (x + y)`. `g'` is continuous on `closedBall 0 r` (`TendstoUniformlyOn.continuousOn`). With `PolydiscCauchy.torusBoundary` let `B k` be the boundary values of `f' k` and `B` those of `g'`; `B k → B` in `C(torus, ℂ)` by uniform convergence on the torus. `cauchyTransform` is continuous linear in the boundary function (`iteratedCauchyFunctional` is a continuous linear map), so for `y ∈ ball 0 r`, `f' k y = cauchyTransform (B k) y` (`cauchyTransform_eq`) tends both to `g' y` and to `cauchyTransform B y`. Hence `g' = cauchyTransform B` on `ball 0 r`, analytic by `analyticAt_cauchyTransform`; translate back as in `analyticOnNhd_of_differentiableOn_finite`. -/
/-- A uniform limit of analytic functions on an open set of `ℂⁿ` is analytic. -/
theorem analyticOnNhd_of_tendstoUniformlyOn {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : ℕ → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U) (hfg : TendstoUniformlyOn f g atTop U) :
    AnalyticOnNhd ℂ g U := by
  intro x hx
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let R : ℝ := r / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hmap : MapsTo (fun y : Fin n → ℂ => x + y) (Metric.closedBall 0 R) U := by
    intro y hy
    apply hrs
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [add_sub_cancel_left] using
      (lt_of_le_of_lt (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
        (by dsimp [R]; linarith : R < r))
  let affine : (Fin n → ℂ) → (Fin n → ℂ) :=
    (fun _ : Fin n → ℂ => x) + (id : (Fin n → ℂ) → (Fin n → ℂ))
  have haffine (y : Fin n → ℂ) : affine y = x + y := by
    simp [affine]
  have hmapAffine : MapsTo affine (Metric.closedBall 0 R) U := by
    intro y hy
    rw [haffine]
    exact hmap hy
  have hgU : ContinuousOn g U :=
    hfg.continuousOn (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun k => (hf k).continuousOn))
  have htranslate_cont : ContinuousOn affine (Metric.closedBall 0 R) :=
    ((continuous_const.add continuous_id).continuousOn)
  have hgcont : ContinuousOn (g ∘ affine) (Metric.closedBall 0 R) :=
    hgU.comp htranslate_cont hmapAffine
  have hdiff (k : ℕ) := (hf k).differentiableOn.comp
    ((differentiable_const x).add differentiable_id).differentiableOn hmapAffine
  let Bk : ℕ → C((Fin n →
      Hilbert16.AdditivePrimitives.PolydiscCauchy.RadiusCircle R), ℂ) := fun k =>
    Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary hR.le
      (f k ∘ affine) (hdiff k).continuousOn
  let B : C((Fin n →
      Hilbert16.AdditivePrimitives.PolydiscCauchy.RadiusCircle R), ℂ) :=
    Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary hR.le
      (g ∘ affine) hgcont
  have hB : Tendsto Bk atTop (nhds B) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hfg _ (Metric.dist_mem_uniformity hε)] with k hk
    have hnorm : ‖Bk k - B‖ < ε := by
      apply ContinuousMap.norm_lt_iff (Bk k - B) hε |>.2
      intro ζ
      have hzU : affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ) ∈ U :=
        hmapAffine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal_mem_closedBall hR.le ζ)
      have hz := hk (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) hzU
      change dist (g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)))
        (f k (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))) < ε at hz
      have hz' :
          ‖f k (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) -
            g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))‖ < ε := by
        simpa only [dist_comm, dist_eq_norm] using hz
      change ‖f k (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) -
        g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))‖ < ε
      exact hz'
    rw [dist_eq_norm]
    exact hnorm
  have hrep (k : ℕ) (y : Fin n → ℂ) (hy : y ∈ Metric.ball 0 R) :
      Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le (Bk k) y =
        f k (affine y) := by
    simpa only [Bk, affine, Function.comp_apply] using
      (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform_eq hR (hdiff k) hy)
  have hcauchy (y : Fin n → ℂ) :
      Tendsto (fun k =>
        Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le (Bk k) y)
        atTop (nhds (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y)) := by
    let K := ∏ j, Hilbert16.AdditivePrimitives.PolydiscCauchy.torusResolvent
      (R := R) j y
    have hmul : Tendsto (fun k => Bk k * K) atTop (nhds (B * K)) := hB.mul_const K
    have hclm :=
      (Hilbert16.AdditivePrimitives.PolydiscCauchy.iteratedCauchyFunctional R hR.le n).continuous
        |>.tendsto (B * K)
    have h := hclm.comp hmul
    simpa only [Function.comp_def,
      Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform, K] using h
  have hmap_ball : ∀ y ∈ Metric.ball 0 R, x + y ∈ U := by
    intro y hy
    exact hmap (Metric.ball_subset_closedBall hy)
  have hEq : ∀ y ∈ Metric.ball 0 R,
      g (x + y) = Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y := by
    intro y hy
    have htoG : Tendsto (fun k => f k (x + y)) atTop (nhds (g (x + y))) :=
      hfg.tendsto_at (hmap_ball y hy)
    have htoC := hcauchy y
    have htoF : Tendsto (fun k => f k (x + y)) atTop
        (nhds (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y)) :=
      Filter.Tendsto.congr' (Filter.Eventually.of_forall fun k => by
        simpa [affine] using hrep k y hy) htoC
    exact tendsto_nhds_unique htoG htoF
  have hanalytic : AnalyticAt ℂ (fun y : Fin n → ℂ => g (x + y)) 0 := by
    apply (Hilbert16.AdditivePrimitives.PolydiscCauchy.analyticAt_cauchyTransform hR B
      (Metric.mem_ball_self hR)).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with y hy
    exact (hEq y hy).symm
  have hanalytic' : AnalyticAt ℂ (fun y : Fin n → ℂ => g (x + y)) (x - x) := by
    simpa only [sub_self] using hanalytic
  have hcomp := hanalytic'.comp (f := fun y : Fin n → ℂ => y - x)
    (analyticAt_id.sub analyticAt_const)
  simpa only [Function.comp_def, add_sub_cancel] using hcomp

end Hilbert16.OneRateLayers
