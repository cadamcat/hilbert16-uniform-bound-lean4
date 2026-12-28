import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.ShortFactorRoom
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.TerminalModels.RealFactorCharts
/-!
# Uniform Cauchy bounds for a bounded analytic factor

On the doubled ball the factor field is analytic and bounded. One-variable
Cauchy estimates along complex coordinate lines give uniform bounds for all
first and second coordinate partials on the inner ball of radius `3R/2`:
first partials by `2B/R`, second partials by `16B/R^2`. Real restriction
turns these into uniform Lipschitz constants for the real factor value
(`L1`) and for one fixed real partial (`L2`), with only the dimension as
extra factor. All constants depend solely on the frame once fitted.
Source: 09-subdivision.tex:69–76,384–401; 10-terminal.tex:199–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set Metric Filter
open scoped Topology

variable {n : ℕ}

/-- sup-norm unit bound for a complex coordinate basis vector. -/
theorem norm_single_one_complex' (i : Fin n) :
    ‖(Pi.single i (1 : ℂ) : ComplexSpace n)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- Derivative along an affine complex line equals `fderiv` applied to the
direction. Mirrors the `deriv_affine_comp` used for coordinate jets. -/
theorem deriv_affine_comp' {F : ComplexSpace n → ℂ} {w : ComplexSpace n}
    {v : ComplexSpace n} (hF : DifferentiableAt ℂ F w) :
    deriv (fun ζ : ℂ => F (w + ζ • v)) 0 = fderiv ℂ F w v := by
  let L : ℂ → ComplexSpace n := fun ζ => w + ζ • v
  have hL : HasDerivAt L v (0 : ℂ) := by
    dsimp only [L]
    simpa [add_comm] using ((hasDerivAt_id (0 : ℂ)).smul_const v).add_const w
  have hF' : HasFDerivAt F (fderiv ℂ F w) (L 0) := by
    simpa [L] using hF.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := (0 : ℂ)) hF' hL.hasFDerivAt
  calc
    deriv (fun ζ : ℂ => F (w + ζ • v)) 0 = deriv (F ∘ L) 0 := rfl
    _ = fderiv ℂ F w v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

/-- A closed ball of radius `R/2` around an inner-ball point stays in the
doubled domain ball. -/
theorem closedBall_half_subset_double {C : ComplexSpace n} {R : ℝ}
    {w : ComplexSpace n} (hw : w ∈ Metric.ball C (3 * R / 2)) :
    Metric.closedBall w (R / 2) ⊆ Metric.ball C (2 * R) := by
  intro y hy
  have h1 : dist y w ≤ R / 2 := Metric.mem_closedBall.mp hy
  have h2 : dist w C < 3 * R / 2 := Metric.mem_ball.mp hw
  rw [Metric.mem_ball]
  calc dist y C ≤ dist y w + dist w C := dist_triangle _ _ _
    _ < R / 2 + 3 * R / 2 := by linarith
    _ = 2 * R := by ring

/-- First-order coordinate jets are bounded by `2B/R` on the inner ball. -/
theorem complex_jet_one_le (E : BoundedAnalyticField n)
    {C : ComplexSpace n} {R : ℝ} (hR : 0 < R)
    (hdom : Metric.ball C (2 * R) ⊆ E.domain)
    {w : ComplexSpace n} (hw : w ∈ Metric.ball C (3 * R / 2)) (j : Fin n) :
    ‖Elimination.complexProfileJet [j] E.value w‖ ≤ 2 * E.bound / R := by
  have hsub : Metric.closedBall w (R / 2) ⊆ E.domain :=
    (closedBall_half_subset_double hw).trans hdom
  have hM : ∀ y ∈ Metric.closedBall w (R / 2), ‖E.value y‖ ≤ E.bound :=
    fun y hy => E.bounded y (hsub hy)
  have hjet := Hilbert16.AdditivePrimitives.norm_complexProfileJet_le
    E.analytic (half_pos hR) hsub hM [j]
  rw [show ([j] : List (Fin n)).length = 1 from rfl, Nat.cast_one,
    pow_one] at hjet
  have hRW : E.bound * (1 / (R / 2)) = 2 * E.bound / R := by
    rw [one_div_div]
    ring
  rwa [hRW] at hjet

/-- Second-order coordinate jets are bounded by `16B/R^2` on the inner ball. -/
theorem complex_jet_two_le (E : BoundedAnalyticField n)
    {C : ComplexSpace n} {R : ℝ} (hR : 0 < R)
    (hdom : Metric.ball C (2 * R) ⊆ E.domain)
    {w : ComplexSpace n} (hw : w ∈ Metric.ball C (3 * R / 2))
    (j k : Fin n) :
    ‖Elimination.complexProfileJet [k, j] E.value w‖ ≤ 16 * E.bound / R ^ 2 := by
  have hsub : Metric.closedBall w (R / 2) ⊆ E.domain :=
    (closedBall_half_subset_double hw).trans hdom
  have hM : ∀ y ∈ Metric.closedBall w (R / 2), ‖E.value y‖ ≤ E.bound :=
    fun y hy => E.bounded y (hsub hy)
  have hjet := Hilbert16.AdditivePrimitives.norm_complexProfileJet_le
    E.analytic (half_pos hR) hsub hM [k, j]
  rw [show ([k, j] : List (Fin n)).length = 2 from rfl, Nat.cast_ofNat] at hjet
  have hRW : E.bound * (2 / (R / 2)) ^ 2 = 16 * E.bound / R ^ 2 := by
    rw [div_div_eq_mul_div]
    ring
  rwa [hRW] at hjet

/-- Real `fderiv` on a coordinate direction equals the real part of the
complex partial, for any analytic `H`. -/
theorem fderiv_re_comp_basis (H : ComplexSpace n → ℂ) {U : Set (ComplexSpace n)}
    (hH : AnalyticOnNhd ℂ H U)
    {a : Space n} (ha : complexify a ∈ U) (j : Fin n) :
    (fderiv ℝ (fun x : Space n => (H (complexify x)).re) a) (Pi.single j 1)
      = ((fderiv ℂ H (complexify a)) (Pi.single j (1 : ℂ))).re := by
  have hGeq : (fun x : Space n => (H (complexify x)).re)
      = Complex.reCLM ∘ H ∘ Hilbert16.TerminalModels.complexifyLinear n := by
    funext x
    simp only [Function.comp_def,
      Hilbert16.TerminalModels.complexifyLinear_apply]
    rfl
  have hF : HasFDerivAt H (fderiv ℂ H (complexify a)) (complexify a) :=
    (hH _ ha).differentiableAt.hasFDerivAt
  have hFr : HasFDerivAt (fun z : ComplexSpace n => H z)
      ((fderiv ℂ H (complexify a)).restrictScalars ℝ) (complexify a) :=
    hF.restrictScalars (𝕜 := ℝ)
  have hC : HasFDerivAt
      (fun x : Space n => Hilbert16.TerminalModels.complexifyLinear n x)
      (Hilbert16.TerminalModels.complexifyLinear n) a :=
    (Hilbert16.TerminalModels.complexifyLinear n).hasFDerivAt
  have hFd : fderiv ℝ (fun x : Space n => (H (complexify x)).re) a
      = Complex.reCLM ∘L (fderiv ℂ H (complexify a)).restrictScalars ℝ ∘L
        Hilbert16.TerminalModels.complexifyLinear n := by
    rw [hGeq]
    exact (Complex.reCLM.hasFDerivAt.comp a (hFr.comp a hC)).fderiv
  have happ := congrArg (fun L : Space n →L[ℝ] ℝ => L (Pi.single j 1)) hFd
  simp only [ContinuousLinearMap.comp_apply] at happ
  have hsingle : complexify (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℂ) := by
    ext k
    simp only [complexify, Pi.single_apply]
    by_cases h : k = j <;> simp [h]
  rw [happ, Hilbert16.TerminalModels.complexifyLinear_apply, hsingle]
  rfl

/-- A length-one complex jet is analytic. -/
theorem analyticOnNhd_jet_single (E : BoundedAnalyticField n) (j : Fin n) :
    AnalyticOnNhd ℂ
      (Elimination.complexProfileJet [j] E.value) E.domain := by
  intro x hx
  have hG : AnalyticAt ℂ (fderiv ℂ E.value) x :=
    AnalyticAt.fderiv (E.analytic x hx)
  let ev : (ComplexSpace n →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))
  have hev0 : AnalyticAt ℂ ⇑ev ((fderiv ℂ E.value) x) :=
    ev.analyticAt _
  have hevfun : (⇑ev) = fun φ : ComplexSpace n →L[ℂ] ℂ =>
      φ (Pi.single j (1 : ℂ)) := by
    funext φ
    exact ContinuousLinearMap.apply_apply _ _
  rw [hevfun] at hev0
  have hcomp := AnalyticAt.fun_comp (x := x) hev0 hG
  have heq : Elimination.complexProfileJet [j] E.value
      = fun w : ComplexSpace n => (fderiv ℂ E.value w) (Pi.single j (1 : ℂ)) :=
    rfl
  rw [heq]
  simpa [Function.comp_def] using hcomp

/-- Coordinate expansion of a real tangent vector. -/
theorem pi_single_expand (d : Space n) :
    d = ∑ j, d j • Pi.single j (1 : ℝ) := by
  funext k
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [Ne.symm hjk]
  · simp

/-- Real `fderiv` applied to a direction, expanded in coordinates. -/
theorem fderiv_expand_sum (G : Space n → ℝ) (p d : Space n) :
    (fderiv ℝ G p) d
      = ∑ j, d j • ((fderiv ℝ G p) (Pi.single j (1 : ℝ))) := by
  conv_lhs => rw [pi_single_expand d]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]

/-- A real segment complexifies into the complex segment. -/
theorem complexify_seg (a b : Space n) (s : ℝ) (d : Space n) (hd : d = b - a) :
    complexify (a + s • d) = (1 - s) • complexify a + s • complexify b := by
  have hlin : ∀ x : Space n, complexify x
      = (Hilbert16.TerminalModels.complexifyLinear n) x := fun x =>
    (Hilbert16.TerminalModels.complexifyLinear_apply x).symm
  have e : a + s • d = (1 - s) • a + s • b := by
    rw [hd]
    module
  rw [e]
  simp only [hlin, map_add, map_smul]

/-- Complexified real segments stay in the inner ball. -/
theorem complexify_seg_mem_ball {C : ComplexSpace n} {R : ℝ}
    {a b : Space n} (ha : complexify a ∈ Metric.ball C (3 * R / 2))
    (hb : complexify b ∈ Metric.ball C (3 * R / 2))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    complexify (a + s • (b - a)) ∈ Metric.ball C (3 * R / 2) := by
  rw [complexify_seg a b s (b - a) rfl]
  have hconv := (convex_ball C (3 * R / 2)).segment_subset ha hb
  apply hconv
  exact ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩

/-- Real analyticity of `Re ∘ H ∘ complexify` at an interior point. -/
theorem analyticAt_re_comp (H : ComplexSpace n → ℂ) {U : Set (ComplexSpace n)}
    (hH : AnalyticOnNhd ℂ H U)
    {a : Space n} (ha : complexify a ∈ U) :
    AnalyticAt ℝ (fun x : Space n => (H (complexify x)).re) a := by
  have h1 : AnalyticAt ℝ (fun x : Space n => H (complexify x)) a :=
    ((hH _ ha).restrictScalars).comp
      (Hilbert16.ScalarSubdivision.complexify_real_analytic n a)
  exact (Complex.reCLM.analyticAt _).comp h1

/-- Uniform Lipschitz bound from uniform complex partial bounds. -/
theorem lipschitz_re_comp_of_jet_bound
    (H : ComplexSpace n → ℂ) {U : Set (ComplexSpace n)}
    (hH : AnalyticOnNhd ℂ H U)
    {C : ComplexSpace n} {R K : ℝ} (hR : 0 < R)
    (hU : Metric.ball C (2 * R) ⊆ U)
    (hbound : ∀ w ∈ Metric.ball C (3 * R / 2), ∀ j : Fin n,
      ‖((fderiv ℂ H w) (Pi.single j (1 : ℂ))).re‖ ≤ K)
    {a b : Space n} (ha : complexify a ∈ Metric.ball C (3 * R / 2))
    (hb : complexify b ∈ Metric.ball C (3 * R / 2)) :
    |(H (complexify a)).re - (H (complexify b)).re|
      ≤ (Fintype.card (Fin n)) * K * dist a b := by
  set d : Space n := b - a with hd
  set G : Space n → ℝ := fun x => (H (complexify x)).re with hG
  set f : ℝ → ℝ := fun s => G (a + s • d) with hf
  have hf0 : f 0 = G a := by simp [hf, hd]
  have hf1 : f 1 = G b := by simp [hf, hd]
  have hsub2 : Metric.ball C (3 * R / 2) ⊆ Metric.ball C (2 * R) :=
    Metric.ball_subset_ball (by linarith [hR])
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      complexify (a + s • d) ∈ U := by
    intro s hs
    exact hU (hsub2 (complexify_seg_mem_ball ha hb hs.1 hs.2))
  have hHas : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f ((fderiv ℝ G (a + s • d)) d) s := by
    intro s hs
    have hmemU : complexify (a + s • d) ∈ U := hmem s hs
    have hline : HasDerivAt (fun t : ℝ => a + t • d) d s := by
      have h0 := (((hasDerivAt_id s).smul_const d).add_const a).congr_deriv (one_smul _ _)
      simpa using h0
    have hF : HasFDerivAt G (fderiv ℝ G (a + s • d)) (a + s • d) := by
      have han : AnalyticAt ℝ G (a + s • d) := by
        simpa [hG] using analyticAt_re_comp H hH hmemU
      exact han.differentiableAt.hasFDerivAt
    exact hF.comp_hasDerivAt s hline
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv f s‖ ≤ (Fintype.card (Fin n)) * K * dist a b := by
    intro s hs
    have hmem' : complexify (a + s • d) ∈ Metric.ball C (3 * R / 2) :=
      complexify_seg_mem_ball ha hb hs.1 hs.2
    have hmemU : complexify (a + s • d) ∈ U := hmem s hs
    rw [(hHas s hs).deriv]
    have hexpand := fderiv_expand_sum (fun x : Space n => (H (complexify x)).re) (a + s • d) d
    have hGeq : (fun x : Space n => (H (complexify x)).re) = G := rfl
    rw [hGeq] at hexpand
    rw [hexpand]
    have hpart : ∀ j : Fin n,
        ‖d j • ((fderiv ℝ G (a + s • d)) (Pi.single j 1))‖ ≤ K * dist a b := by
      intro j
      have hbridge := fderiv_re_comp_basis H hH hmemU j
      have hGeq2 : (fun x : Space n => (H (complexify x)).re) = G := rfl
      rw [hGeq2] at hbridge
      rw [hbridge]
      have hRe : ‖(((fderiv ℂ H (complexify (a + s • d))) (Pi.single j (1 : ℂ))).re)‖
          ≤ K :=
        hbound _ hmem' j
      calc ‖d j • ((fderiv ℂ H (complexify (a + s • d))) (Pi.single j (1 : ℂ))).re‖
          = ‖d j‖ * ‖((fderiv ℂ H (complexify (a + s • d))) (Pi.single j (1 : ℂ))).re‖ := norm_smul _ _
        _ ≤ ‖d‖ * K := by
            apply mul_le_mul _ hRe (norm_nonneg _) (by positivity)
            exact norm_le_pi_norm d j
        _ = K * dist a b := by
            rw [hd, dist_eq_norm, norm_sub_rev]
            ring
    calc ‖∑ j, d j • ((fderiv ℝ G (a + s • d)) (Pi.single j 1))‖
        ≤ ∑ j, ‖d j • ((fderiv ℝ G (a + s • d)) (Pi.single j 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, K * dist a b := Finset.sum_le_sum (fun j _ => hpart j)
      _ = (Fintype.card (Fin n)) * K * dist a b := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hMVT := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) => (hHas s hs).differentiableAt)
    (fun s hs => hderiv s hs) (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [hf1, hf0] at hMVT
  simpa [Real.norm_eq_abs, dist_eq_norm, norm_sub_rev, mul_one] using hMVT

end Hilbert16.BoxKernels
