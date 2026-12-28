import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
/-!
# Conjugation of a holomorphic function
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set

/-- The conjugate of a complex number has the same norm. -/
private lemma norm_star_complex (z : ℂ) : ‖star z‖ = ‖z‖ :=
  Complex.norm_conj z

/-- Coordinatewise conjugation does not increase the sup norm on `Fin d → ℂ`. -/
private lemma norm_star_pi_le {d : ℕ} (x : Fin d → ℂ) : ‖star x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => by
    rw [Pi.star_apply, norm_star_complex]
    exact norm_le_pi_norm x i

/-- Coordinatewise conjugation preserves the sup norm on `Fin d → ℂ`. -/
private lemma norm_star_pi {d : ℕ} (x : Fin d → ℂ) : ‖star x‖ = ‖x‖ :=
  le_antisymm (norm_star_pi_le x) (by simpa only [star_star] using norm_star_pi_le (star x))

/-- Conjugating the arguments of a family of functions commutes with updating one argument. -/
private lemma star_update_fun {d n : ℕ} [DecidableEq (Fin n)]
    (m : Fin n → Fin d → ℂ) (i : Fin n) (v : Fin d → ℂ) :
    (fun j => star (Function.update m i v j)) =
      Function.update (fun j => star (m j)) i (star v) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

/-- Evaluating a multilinear form at conjugated, once-updated arguments. -/
private lemma star_update_apply {d n : ℕ} [DecidableEq (Fin n)]
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ) (m : Fin n → Fin d → ℂ)
    (i : Fin n) (v : Fin d → ℂ) :
    p (fun j => star (Function.update m i v j)) =
      p (Function.update (fun j => star (m j)) i (star v)) :=
  congrArg (⇑p) (star_update_fun m i v)

/-- The form `m ↦ conj (p (conj m₁), …, conj (mₙ))` on `Fin d → ℂ`, which is complex multilinear
because conjugation exchanges scalar multiplication by `c` with multiplication by `conj c`. -/
private def starMultilinear {d n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ) :
    MultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ where
  toFun m := star (p fun i => star (m i))
  map_update_add' m i x y := by
    show star (p fun j => star (Function.update m i (x + y) j)) =
      star (p fun j => star (Function.update m i x j)) +
        star (p fun j => star (Function.update m i y j))
    rw [star_update_apply p m i (x + y), star_update_apply p m i x,
      star_update_apply p m i y, star_add, ContinuousMultilinearMap.map_update_add, star_add]
  map_update_smul' m i c x := by
    have hs : ∀ (c : ℂ) (x : Fin d → ℂ), star (c • x) = star c • star x := fun c x => by
      funext j
      simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
    show star (p fun j => star (Function.update m i (c • x) j)) =
      c • star (p fun j => star (Function.update m i x j))
    rw [star_update_apply p m i (c • x), star_update_apply p m i x, hs,
      ContinuousMultilinearMap.map_update_smul]
    simp only [smul_eq_mul, star_mul', star_star]

/-- Norm bound for `starMultilinear`, using that conjugation does not increase norms. -/
private lemma norm_starMultilinear_le {d n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ) (m : Fin n → Fin d → ℂ) :
    ‖starMultilinear p m‖ ≤ ‖p‖ * ∏ i, ‖m i‖ := by
  show ‖star (p fun i => star (m i))‖ ≤ ‖p‖ * ∏ i, ‖m i‖
  calc ‖star (p fun i => star (m i))‖ = ‖p fun i => star (m i)‖ := norm_star_complex _
    _ ≤ ‖p‖ * ∏ i, ‖star (m i)‖ := p.le_opNorm _
    _ ≤ ‖p‖ * ∏ i, ‖m i‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => norm_star_pi_le (m i))
          (norm_nonneg _)

/-- The conjugated multilinear form as a continuous multilinear map. -/
private def starContMultilinear {d n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ :=
  (starMultilinear p).mkContinuous ‖p‖ (norm_starMultilinear_le p)

private lemma norm_starContMultilinear_le {d n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ) :
    ‖starContMultilinear p‖ ≤ ‖p‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg p) (norm_starMultilinear_le p)

/-- Termwise conjugation of a formal power series on `Fin d → ℂ`. -/
private def starSeries {d : ℕ} (p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ) :
    FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ :=
  fun n => starContMultilinear (p n)

/- Proof sketch. At `y` with `star y ∈ U`, `f` has a power series `p` at `star y`; conjugating every coefficient (the multilinear maps `(conj ∘ p n ∘ conj)`, i.e. `ContinuousMultilinearMap` composed with the conjugate-linear isometry `starL'`/`Complex.conjCLE` on both sides) gives a power series of `y ↦ star (f (star y))` at `y` with the same radius (`HasFPowerSeriesAt`). Alternatively: `DifferentiableAt ℂ` of the conjugated map from the real Fréchet derivative (`conjCLE`-composition of the complex-linear derivative is complex linear), on an open set, and finite-dimensional complex differentiability on an open set gives analyticity (`DifferentiableOn.analyticOnNhd`). -/
/-- If `f` is holomorphic on `U`, then `y ↦ conj (f (conj y))` is holomorphic on the conjugate set. -/
theorem analyticOnNhd_star_comp_star {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)}
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun y => star (f (star y))) {y | star y ∈ U} := by
  intro y hy
  obtain ⟨p, r, hr⟩ := hf (star y) hy
  have hq : HasFPowerSeriesOnBall (fun y => star (f (star y))) (starSeries p) y r := by
    refine ⟨hr.r_le.trans
      (FormalMultilinearSeries.radius_le_of_le fun n => norm_starContMultilinear_le (p n)),
      hr.r_pos, ?_⟩
    intro w hw
    have hw' : star w ∈ Metric.eball (0 : Fin d → ℂ) r := by
      simpa [Metric.mem_eball, edist_dist, dist_zero_right, norm_star_pi] using hw
    have h1 := Complex.hasSum_conj'.2 (hr.hasSum hw')
    simp only [star_add]
    exact h1
  exact hq.analyticAt

end Hilbert16.OneRateLayers
