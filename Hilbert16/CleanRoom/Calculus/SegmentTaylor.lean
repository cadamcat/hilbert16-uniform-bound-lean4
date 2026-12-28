import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.JetFiltration
/-! # Taylor expansion along a short segment with all derivatives

The functions are smooth and their derivatives in the independent directions have order zero on the segments; their
anti-Cauchy–Riemann derivatives in the moved coordinates have every order. Then the value at the far end of the
segment is the finite Taylor sum of the complex derivatives at the near end, up to the order of the omitted degree,
with every derivative in the remaining inputs. The remainder is estimated as a differentiated function on the segment;
no smallness is differentiated.
Source: `04-calculus.tex:1009–1031`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {d e q : ℕ}

/-! ### Complex derivatives -/

/-- The complex derivative in one coordinate. Source: `04-calculus.tex:1012–1029`. -/
def wirt (c : Fin e) (f : ComplexSpace e → ℂ) : ComplexSpace e → ℂ := fun x =>
  (1 / 2 : ℂ) * (slotD (c, false) f x - Complex.I * slotD (c, true) f x)

/-- The anti-Cauchy–Riemann derivative in one coordinate. -/
def wirtBar (c : Fin e) (f : ComplexSpace e → ℂ) : ComplexSpace e → ℂ := fun x =>
  (1 / 2 : ℂ) * (slotD (c, false) f x + Complex.I * slotD (c, true) f x)

/-- Iterated complex derivatives in the moved coordinates. -/
def wirtJet (j : Fin q → Fin e) : List (Fin q) → (ComplexSpace e → ℂ) → ComplexSpace e → ℂ
  | [], f => f
  | c :: w, f => wirt (j c) (wirtJet j w f)

theorem SmoothAt.wirt {f : ComplexSpace e → ℂ} {x : ComplexSpace e} (h : SmoothAt f x) (c : Fin e) :
    SmoothAt (wirt c f) x :=
  contDiffAt_const.mul ((h.slotD _).sub (contDiffAt_const.mul (h.slotD _)))

theorem SmoothAt.wirtBar {f : ComplexSpace e → ℂ} {x : ComplexSpace e} (h : SmoothAt f x) (c : Fin e) :
    SmoothAt (wirtBar c f) x :=
  contDiffAt_const.mul ((h.slotD _).add (contDiffAt_const.mul (h.slotD _)))

theorem SmoothAt.wirtJet {f : ComplexSpace e → ℂ} {x : ComplexSpace e} (h : SmoothAt f x) (j : Fin q → Fin e)
    (w : List (Fin q)) : SmoothAt (wirtJet j w f) x := by
  induction w with
  | nil => exact h
  | cons c w ih => exact ih.wirt (j c)

theorem slotD_combination {f g : ComplexSpace e → ℂ} {x : ComplexSpace e} (hf : SmoothAt f x) (hg : SmoothAt g x)
    (a b : ℂ) (s : ComplexDerivativeSlot e) :
    slotD s (fun y => a * (f y + b * g y)) =ᶠ[𝓝 x] fun y => a * (slotD s f y + b * slotD s g y) := by
  filter_upwards [hf.near, hg.near] with y fy gy
  have h : HasFDerivAt (fun y => a * (f y + b * g y)) (a • (fderiv ℝ f y + b • fderiv ℝ g y)) y :=
    (fy.hasFDerivAt.add (gy.hasFDerivAt.const_mul b)).const_mul a
  simp only [slotD, h.fderiv, smul_apply, add_apply, smul_eq_mul]

/-- The two kinds of derivatives commute. Source: `04-calculus.tex:1012–1029`. -/
theorem wirtBar_wirt {f : ComplexSpace e → ℂ} {x : ComplexSpace e} (h : SmoothAt f x) (c c' : Fin e) :
    wirtBar c (wirt c' f) =ᶠ[𝓝 x] wirt c' (wirtBar c f) := by
  have minus (g : ComplexSpace e → ℂ) (c : Fin e) :
      wirt c g = fun y => (1 / 2 : ℂ) * (slotD (c, false) g y + -Complex.I * slotD (c, true) g y) := by
    funext y
    simp only [wirt]
    ring
  have comm (s t : ComplexDerivativeSlot e) := slotD_comm h s t
  have one (s : ComplexDerivativeSlot e) := slotD_combination (h.slotD (c', false)) (h.slotD (c', true)) (1 / 2) (-Complex.I) s
  have two (s : ComplexDerivativeSlot e) := slotD_combination (h.slotD (c, false)) (h.slotD (c, true)) (1 / 2) Complex.I s
  rw [minus f c', minus _ c']
  unfold wirtBar
  filter_upwards [one (c, false), one (c, true), two (c', false), two (c', true), comm (c, false) (c', false),
    comm (c, false) (c', true), comm (c, true) (c', false), comm (c, true) (c', true)] with y h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

theorem wirt_congr {f g : ComplexSpace e → ℂ} {x : ComplexSpace e} (h : f =ᶠ[𝓝 x] g) (c : Fin e) :
    wirt c f =ᶠ[𝓝 x] wirt c g := by
  filter_upwards [slotD_congr h (c, false), slotD_congr h (c, true)] with y h1 h2
  simp only [wirt, h1, h2]

theorem wirtBar_wirtJet {f : ComplexSpace e → ℂ} {x : ComplexSpace e} (h : SmoothAt f x) (c : Fin e)
    (j : Fin q → Fin e) (w : List (Fin q)) : wirtBar c (wirtJet j w f) =ᶠ[𝓝 x] wirtJet j w (wirtBar c f) := by
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons c' w ih => exact (wirtBar_wirt (h.wirtJet j w) c (j c')).trans (wirt_congr ih (j c'))

/-- A real derivative in a direction of the moved coordinates. -/
theorem fderiv_direction {f : ComplexSpace e → ℂ} (x : ComplexSpace e) (j : Fin q → Fin e) (δ : Fin q → ℂ) :
    fderiv ℝ f x (fun l => ∑ r, if j r = l then δ r else 0) =
      ∑ r, (wirt (j r) f x * δ r + wirtBar (j r) f x * (starRingEnd ℂ) (δ r)) := by
  have single (r : Fin q) : (fun l => if j r = l then δ r else 0 : ComplexSpace e) =
      (δ r).re • (Pi.single (j r) 1 : ComplexSpace e) + (δ r).im • (Pi.single (j r) Complex.I : ComplexSpace e) := by
    funext l
    by_cases h : j r = l
    · subst h
      simp [Complex.re_add_im]
    · simp [h, Pi.single_eq_of_ne (Ne.symm h)]
  have total : (fun l => ∑ r, if j r = l then δ r else 0 : ComplexSpace e) =
      ∑ r, (fun l => if j r = l then δ r else 0 : ComplexSpace e) := by
    funext l
    simp only [Finset.sum_apply]
  rw [total, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [single, map_add, map_smul, map_smul]
  have e1 : slotD (j r, false) f x = fderiv ℝ f x (Pi.single (j r) 1) := rfl
  have e2 : slotD (j r, true) f x = fderiv ℝ f x (Pi.single (j r) Complex.I) := rfl
  simp only [wirt, wirtBar, e1, e2, Complex.real_smul]
  have h : δ r = ((δ r).re : ℂ) + ((δ r).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
  have h' : (starRingEnd ℂ) (δ r) = ((δ r).re : ℂ) - ((δ r).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h']
  nth_rewrite 3 [h]
  linear_combination (((δ r).im : ℂ) * fderiv ℝ f x (Pi.single (j r) Complex.I)) * Complex.I_sq

/-! ### Mixed derivatives in a real parameter -/

theorem jet_congr {f g : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g)
    (w : List (ComplexDerivativeSlot d)) : complexIndependentJet w f =ᶠ[𝓝 x] complexIndependentJet w g := by
  induction w with
  | nil => exact h
  | cons s w ih =>
    rw [jet_cons, jet_cons]
    exact slotD_congr ih s

/-- Derivatives in the independent directions commute with the derivative in a real parameter.
Source: `04-calculus.tex:101–109`. -/
theorem jet_parameter {E : ℝ × ComplexSpace d → ℂ} {t : ℝ} {x : ComplexSpace d}
    (smooth : ContDiffAt ℝ (⊤ : ℕ∞) E (t, x)) (w : List (ComplexDerivativeSlot d)) :
    HasDerivAt (fun t' => complexIndependentJet w (fun y => E (t', y)) x)
      (complexIndependentJet w (fun y => fderiv ℝ E (t, y) (1, 0)) x) t := by
  induction w using List.reverseRecOn generalizing E with
  | nil =>
    have inner : HasDerivAt (fun t' : ℝ => (t', x)) ((1 : ℝ), (0 : ComplexSpace d)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t inner
  | append_singleton w s ih =>
    let v : ComplexSpace d := Pi.single s.1 (if s.2 then Complex.I else 1)
    let Es : ℝ × ComplexSpace d → ℂ := fun p => fderiv ℝ E p (0, v)
    have smoothD : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ E) (t, x) := smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have two : ContDiffAt ℝ 2 E (t, x) := smooth.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top)
    have key := ih (E := Es) (smoothD.clm_apply contDiffAt_const)
    have near : ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ E p := by
      filter_upwards [two.eventually (by simp)] with p hp
      exact hp.differentiableAt (by simp)
    have slice (p : ℝ × ComplexSpace d) (hp : DifferentiableAt ℝ E p) :
        slotD s (fun y => E (p.1, y)) p.2 = Es p := by
      have inner : HasFDerivAt (fun y : ComplexSpace d => (p.1, y))
          ((0 : ComplexSpace d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ComplexSpace d))) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have := (hp.hasFDerivAt.comp p.2 inner).fderiv
      change fderiv ℝ (E ∘ fun y => (p.1, y)) p.2 v = _
      rw [this]
      rfl
    have before : ∀ᶠ t' in 𝓝 t, slotD s (fun y => E (t', y)) =ᶠ[𝓝 x] fun y => Es (t', y) := by
      rw [nhds_prod_eq] at near
      filter_upwards [near.curry] with t' h
      filter_upwards [h] with y hy
      exact slice (t', y) hy
    have second (p : ℝ × ComplexSpace d) (hp : ContDiffAt ℝ 2 E p) (a b : ℝ × ComplexSpace d) :
        fderiv ℝ (fun z => fderiv ℝ E z a) p b = fderiv ℝ (fderiv ℝ E) p b a := by
      have der : DifferentiableAt ℝ (fderiv ℝ E) p := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      rw [fderiv_clm_apply der (differentiableAt_const a)]
      simp
    have after : slotD s (fun y => fderiv ℝ E (t, y) (1, 0)) =ᶠ[𝓝 x] fun y => fderiv ℝ Es (t, y) (1, 0) := by
      have near2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 E (t, y) :=
        (Continuous.tendsto (f := fun y : ComplexSpace d => (t, y)) (by fun_prop) x).eventually (two.eventually (by simp))
      filter_upwards [near2] with y hy
      have der : DifferentiableAt ℝ (fun p => fderiv ℝ E p (1, 0)) (t, y) :=
        ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply (differentiableAt_const _)
      have inner : HasFDerivAt (fun y : ComplexSpace d => (t, y))
          ((0 : ComplexSpace d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ComplexSpace d))) y :=
        (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
      have chain := (der.hasFDerivAt.comp y inner).fderiv
      change fderiv ℝ ((fun p => fderiv ℝ E p (1, 0)) ∘ fun y => (t, y)) y v = _
      rw [chain]
      change fderiv ℝ (fun p => fderiv ℝ E p (1, 0)) (t, y) (0, v) = fderiv ℝ (fun p => fderiv ℝ E p (0, v)) (t, y) (1, 0)
      rw [second _ hy, second _ hy]
      exact (hy.isSymmSndFDerivAt (by simp)) _ _
    simp only [jet_concat]
    have value := (jet_congr after w).self_of_nhds
    rw [value]
    exact key.congr_of_eventuallyEq (before.mono fun t' h => (jet_congr h w).self_of_nhds)

/-- The finite Taylor remainder of a chain of functions whose derivatives are the next ones up to an error. -/
theorem chain_remainder (K : ℕ) (φ ρ : ℕ → ℝ → ℂ) {C : ℝ}
    (step : ∀ h < K, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (φ h) (φ (h + 1) t + ρ h t) t)
    (top : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ K t‖ ≤ C) (error : ∀ h < K, ∀ t ∈ Icc (0 : ℝ) 1, ‖ρ h t‖ ≤ C) :
    ‖φ 0 1 - ∑ h ∈ Finset.range K, (1 / (h.factorial : ℂ)) * φ h 0‖ ≤ (1 + K) * C := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (top 0 ⟨le_rfl, zero_le_one⟩)
  rcases Nat.eq_zero_or_pos K with rfl | pos
  · simpa using top 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
  let a (h : ℕ) (t : ℝ) : ℂ := ((1 - t : ℝ) : ℂ) ^ h * (1 / (h.factorial : ℂ))
  have a_next (h : ℕ) (t : ℝ) : HasDerivAt (a (h + 1)) (-a h t) t := by
    have inner : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).ofReal_comp
    have := (inner.pow (h + 1)).mul_const (1 / ((h + 1).factorial : ℂ))
    convert this using 1
    have f0 : ((h.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h.factorial_ne_zero
    have h0 : ((h : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
    simp only [a, Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
  have a_bound (h : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖a h t‖ ≤ 1 := by
    have s0 : 0 ≤ 1 - t := by linarith [ht.2]
    have s1 : 1 - t ≤ 1 := by linarith [ht.1]
    have f1 : (1 : ℝ) ≤ (h.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h.factorial_ne_zero
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg s0, norm_div, norm_one, Complex.norm_natCast]
    exact mul_le_one₀ (pow_le_one₀ s0 s1) (by positivity) ((div_le_one (by linarith)).mpr f1)
  let Pt (N : ℕ) (t : ℝ) : ℂ := ∑ h ∈ Finset.range N, a h t * φ h t
  have deriv (N : ℕ) (le : N ≤ L) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (Pt (N + 1)) (a N t * φ (N + 1) t + ∑ h ∈ Finset.range (N + 1), a h t * ρ h t) t := by
    induction N with
    | zero =>
      have one : Pt (0 + 1) = φ 0 := by
        funext t
        simp [Pt, a]
      rw [one]
      simpa [a] using step 0 (by omega) t ht
    | succ N ih =>
      have := (ih (by omega)).add ((a_next N t).mul (step (N + 1) (by omega) t ht))
      have split : Pt (N + 1 + 1) = Pt (N + 1) + (a (N + 1) * φ (N + 1)) := by
        funext t
        simp only [Pt, Finset.sum_range_succ, Pi.add_apply, Pi.mul_apply]
      rw [split]
      convert this using 1
      rw [Finset.sum_range_succ _ (N + 1)]
      ring
  have bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖a L t * φ (L + 1) t + ∑ h ∈ Finset.range (L + 1), a h t * ρ h t‖ ≤ (1 + (L + 1 : ℕ)) * C := by
    refine (norm_add_le _ _).trans ?_
    have first : ‖a L t * φ (L + 1) t‖ ≤ C := by
      rw [norm_mul]
      calc _ ≤ 1 * C := mul_le_mul (a_bound L t ht) (top t ht) (norm_nonneg _) zero_le_one
        _ = C := one_mul C
    have rest : ‖∑ h ∈ Finset.range (L + 1), a h t * ρ h t‖ ≤ (L + 1 : ℕ) * C := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _h ∈ Finset.range (L + 1), C := Finset.sum_le_sum fun h hh => by
            rw [norm_mul]
            calc _ ≤ 1 * C := mul_le_mul (a_bound h t ht) (error h (Finset.mem_range.mp hh) t ht) (norm_nonneg _) zero_le_one
              _ = C := one_mul C
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have mean := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (deriv L le_rfl t ht).hasDerivWithinAt) bound (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  have one : Pt (L + 1) 1 = φ 0 1 := by
    change ∑ h ∈ Finset.range (L + 1), a h 1 * φ h 1 = _
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos L)) fun h _ h0 => by simp [a, h0]]
    simp [a]
  have zero : Pt (L + 1) 0 = ∑ h ∈ Finset.range (L + 1), (1 / (h.factorial : ℂ)) * φ h 0 := by
    simp [Pt, a]
  rw [one, zero] at mean
  simpa using mean

/-! ### Orders on the segments -/

variable {I : Type*} {H : Filter I} {Λ : I → ℝ} {X : I → ComplexSpace d}

/-- The points of the segments, uniformly in the parameter. -/
abbrev segments (H : Filter I) : Filter (I × ℝ) := H ×ˢ 𝓟 (Icc (0 : ℝ) 1)

theorem eventually_segments {P : I × ℝ → Prop} :
    (∀ᶠ p in segments H, P p) ↔ ∀ᶠ i in H, ∀ t ∈ Icc (0 : ℝ) 1, P (i, t) := by
  rw [segments, eventually_prod_principal_iff]

theorem segments_large (large : Tendsto Λ H atTop) : Tendsto (fun p : I × ℝ => Λ p.1) (segments H) atTop :=
  large.comp tendsto_fst

/-- An order along the filter is one along the segments, for functions which do not see the parameter. -/
theorem JetOrder.along {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M u) :
    JetOrder (segments H) (fun p => Λ p.1) (fun p => X p.1) N M fun p => u p.1 where
  smooth := tendsto_fst.eventually h.smooth
  word w hw L hL := tendsto_fst.eventually (h.word w hw L hL)

theorem JetOrder.wirt (large : Tendsto Λ H atTop) {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ}
    (h : JetOrder H Λ X (N + 1) M u) (c : Fin d) : JetOrder H Λ X N M fun i => wirt c (u i) :=
  ((h.slot (c, false)).sub large ((h.slot (c, true)).smul large Complex.I)).smul large (1 / 2)

theorem JetOrder.wirtBar (large : Tendsto Λ H atTop) {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ}
    (h : JetOrder H Λ X (N + 1) M u) (c : Fin d) : JetOrder H Λ X N M fun i => wirtBar c (u i) :=
  ((h.slot (c, false)).add large ((h.slot (c, true)).smul large Complex.I)).smul large (1 / 2)

theorem JetOrder.wirtJet (large : Tendsto Λ H atTop) {M : ℝ} {u : I → ComplexSpace d → ℂ}
    (h : ∀ N, JetOrder H Λ X N M u) (j : Fin q → Fin d) (w : List (Fin q)) (N : ℕ) :
    JetOrder H Λ X N M fun i => wirtJet j w (u i) := by
  induction w generalizing N with
  | nil => exact h N
  | cons c w ih => exact (ih (N + 1)).wirt large (j c)

theorem JetOrder.prod (large : Tendsto Λ H atTop) {N : ℕ} {c : ℝ} {h : ℕ} {f : Fin h → I → ComplexSpace d → ℂ}
    (hf : ∀ t, JetOrder H Λ X N c (f t)) : JetOrder H Λ X N (h * c) (∏ t, f t) := by
  induction h with
  | zero =>
    have := JetOrder.bounded (H := H) (Λ := Λ) (X := X) large N (c := fun _ => 1) (Eventually.of_forall fun _ => le_rfl)
    rw [Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_zero, zero_mul]
    exact this
  | succ h ih =>
    rw [Fin.prod_univ_succ]
    have := (hf 0).mul large (ih fun t => hf t.succ)
    convert this using 1
    push_cast
    ring

/-- The direction of the segments. -/
def direction (j : Fin q → Fin e) (δ : Fin q → I → ComplexSpace d → ℂ) (i : I) (y : ComplexSpace d) : ComplexSpace e :=
  fun l => ∑ r, if j r = l then δ r i y else 0

/-- The point of the segment at the parameter `t`. -/
def segmentPoint (φ : I → ComplexSpace d → ComplexSpace e) (j : Fin q → Fin e) (δ : Fin q → I → ComplexSpace d → ℂ)
    (i : I) (t : ℝ) (y : ComplexSpace d) : ComplexSpace e := φ i y + t • direction j δ i y

/-- Values at the far end of short segments are the finite Taylor sums of the complex derivatives at the near end, up
to the order of the omitted degree, with all derivatives in the remaining inputs.
Source: `04-calculus.tex:1009–1031`. -/
theorem segment_taylor (large : Tendsto Λ H atTop) (j : Fin q → Fin e) (u : I → ComplexSpace e → ℂ)
    (φ : I → ComplexSpace d → ComplexSpace e) (δ : Fin q → I → ComplexSpace d → ℂ) {c : ℝ} (c0 : 0 ≤ c)
    (tame : ∀ N, JetOrder (segments H) (fun p => Λ p.1) (fun p => segmentPoint φ j δ p.1 p.2 (X p.1)) N 0 fun p => u p.1)
    (holo : ∀ r N M, JetOrder (segments H) (fun p => Λ p.1) (fun p => segmentPoint φ j δ p.1 p.2 (X p.1)) N M
      fun p => wirtBar (j r) (u p.1))
    (smooth : ∀ᶠ i in H, ∀ l, SmoothAt (fun y => φ i y l) (X i))
    (graph : ∀ l s N, JetOrder H Λ X N 0 fun i => slotD s fun y => φ i y l)
    (small : ∀ r N, JetOrder H Λ X N c (δ r)) (K N : ℕ) :
    JetOrder H Λ X N (K * c) fun i y => u i (segmentPoint φ j δ i 1 y) -
      ∑ h ∈ Finset.range K, (1 / (h.factorial : ℂ)) * ∑ color : Fin h → Fin q,
        wirtJet j (List.ofFn color) (u i) (φ i y) * ∏ s, δ (color s) i y := by
  have large' := segments_large large
  -- the parameter and the points of the segments
  have param (N : ℕ) : JetOrder (segments H) (fun p => Λ p.1) (fun p => X p.1) N 0
      fun p (_ : ComplexSpace d) => (p.2 : ℂ) :=
    JetOrder.bounded large' N (C := 1) (eventually_segments.mpr (Eventually.of_forall fun i t ht => by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2))
  have dir (l : Fin e) (N : ℕ) : JetOrder H Λ X N 0 fun i y => direction j δ i y l := by
    have := JetOrder.sum large Finset.univ (N := N) (M := 0) (u := fun r i y => if j r = l then δ r i y else 0)
      fun r _ => by
        by_cases h : j r = l
        · simpa only [ite_eq_left h] using (small r N).mono c0
        · simp only [ite_eq_right h]
          exact JetOrder.zero N 0
    refine this.congr (Eventually.of_forall fun i => Eventually.of_forall fun y => ?_)
    simp only [Finset.sum_apply, direction]
  have pointSmooth : ∀ᶠ p in segments H, ∀ l, SmoothAt (fun y => segmentPoint φ j δ p.1 p.2 y l) (X p.1) := by
    refine tendsto_fst.eventually (p := fun i => ∀ t : ℝ, ∀ l, SmoothAt (fun y => segmentPoint φ j δ i t y l) (X i)) ?_
      |>.mono fun p h => h p.2
    filter_upwards [smooth, eventually_all.mpr fun l => (dir l 0).smooth] with i a b t l
    exact (a l).add ((b l).const_smul t)
  have pointTame (l : Fin e) (s : ComplexDerivativeSlot d) (N : ℕ) :
      JetOrder (segments H) (fun p => Λ p.1) (fun p => X p.1) N 0
        fun p => slotD s fun y => segmentPoint φ j δ p.1 p.2 y l := by
    have moved := ((param (N + 1)).mul large' (dir l (N + 1)).along).slot s
    rw [zero_add] at moved
    refine ((graph l s N).along.add large' moved).congr ?_
    have both : ∀ᶠ i in H, (∀ l, SmoothAt (fun y => φ i y l) (X i)) ∧ SmoothAt (fun y => direction j δ i y l) (X i) := by
      filter_upwards [smooth, (dir l 0).smooth] with i a b using ⟨a, b⟩
    refine (tendsto_fst.eventually both).mono fun p h => ?_
    have := slotD_add (h.1 l) (contDiffAt_const (c := ((p.2 : ℝ) : ℂ)) |>.mul h.2) s
    refine this.symm.trans (Eventually.of_forall fun y => ?_)
    rfl
  have pulled {f : I → ComplexSpace e → ℂ} {M : ℝ} {N : ℕ} (hf : JetOrder (segments H) (fun p => Λ p.1)
      (fun p => segmentPoint φ j δ p.1 p.2 (X p.1)) N M fun p => f p.1) :
      JetOrder (segments H) (fun p => Λ p.1) (fun p => X p.1) N M fun p y => f p.1 (segmentPoint φ j δ p.1 p.2 y) :=
    JetOrder.comp large' (u := fun p => f p.1) (φ := fun p => segmentPoint φ j δ p.1 p.2) hf pointSmooth
      fun l s => pointTame l s N
  -- the terms of the expansion and the errors
  let W (h : ℕ) (color : Fin h → Fin q) (i : I) : ComplexSpace e → ℂ := wirtJet j (List.ofFn color) (u i)
  let E (h : ℕ) (p : I × ℝ) (y : ComplexSpace d) : ℂ :=
    ∑ color : Fin h → Fin q, W h color p.1 (segmentPoint φ j δ p.1 p.2 y) * ∏ s, δ (color s) p.1 y
  let R (h : ℕ) (p : I × ℝ) (y : ComplexSpace d) : ℂ :=
    ∑ color : Fin h → Fin q, ∑ r, wirtBar (j r) (W h color p.1) (segmentPoint φ j δ p.1 p.2 y) *
      (starRingEnd ℂ) (δ r p.1 y) * ∏ s, δ (color s) p.1 y
  have factors (h : ℕ) (color : Fin h → Fin q) (N : ℕ) :
      JetOrder H Λ X N (h * c) fun i y => ∏ s, δ (color s) i y := by
    refine (JetOrder.prod large (f := fun s => δ (color s)) fun s => small (color s) N).congr
      (Eventually.of_forall fun i => Eventually.of_forall fun y => ?_)
    simp only [Finset.prod_apply]
  have hW (h : ℕ) (color : Fin h → Fin q) (N : ℕ) : JetOrder (segments H) (fun p => Λ p.1)
      (fun p => segmentPoint φ j δ p.1 p.2 (X p.1)) N 0 fun p => W h color p.1 :=
    JetOrder.wirtJet large' (u := fun p => u p.1) tame j (List.ofFn color) N
  have hWbar (h : ℕ) (color : Fin h → Fin q) (r : Fin q) (N : ℕ) (M : ℝ) : JetOrder (segments H) (fun p => Λ p.1)
      (fun p => segmentPoint φ j δ p.1 p.2 (X p.1)) N M fun p => wirtBar (j r) (W h color p.1) := by
    refine (JetOrder.wirtJet large' (u := fun p => wirtBar (j r) (u p.1)) (fun N => holo r N M) j (List.ofFn color) N).congr ?_
    exact (tame 0).smooth.mono fun p hp => (wirtBar_wirtJet hp (j r) j (List.ofFn color)).symm
  have hE (h N : ℕ) : JetOrder (segments H) (fun p => Λ p.1) (fun p => X p.1) N (h * c) (E h) := by
    have := JetOrder.sum large' Finset.univ (N := N) (M := h * c)
      (u := fun (color : Fin h → Fin q) (p : I × ℝ) y => W h color p.1 (segmentPoint φ j δ p.1 p.2 y) * ∏ s, δ (color s) p.1 y)
      fun color _ => by
        have := (pulled (hW h color N)).mul large' (factors h color N).along
        rwa [zero_add] at this
    refine this.congr (Eventually.of_forall fun p => Eventually.of_forall fun y => ?_)
    simp only [Finset.sum_apply, E]
  have hR (h N : ℕ) (M : ℝ) : JetOrder (segments H) (fun p => Λ p.1) (fun p => X p.1) N M (R h) := by
    have := JetOrder.sum large' Finset.univ (N := N) (M := M)
      (u := fun (color : Fin h → Fin q) (p : I × ℝ) y => ∑ r, wirtBar (j r) (W h color p.1) (segmentPoint φ j δ p.1 p.2 y) *
        (starRingEnd ℂ) (δ r p.1 y) * ∏ s, δ (color s) p.1 y)
      fun color _ => by
        have := JetOrder.sum large' Finset.univ (N := N) (M := M)
          (u := fun (r : Fin q) (p : I × ℝ) y => wirtBar (j r) (W h color p.1) (segmentPoint φ j δ p.1 p.2 y) *
            (starRingEnd ℂ) (δ r p.1 y) * ∏ s, δ (color s) p.1 y)
          fun r _ => by
            have := ((pulled (f := fun i => wirtBar (j r) (W h color i)) (hWbar h color r N M)).mul large' (((small r N).mono c0).conj large).along).mul large'
              ((factors h color N).mono (mul_nonneg h.cast_nonneg c0)).along
            rwa [add_zero, add_zero] at this
        refine this.congr (Eventually.of_forall fun p => Eventually.of_forall fun y => ?_)
        simp only [Finset.sum_apply]
    refine this.congr (Eventually.of_forall fun p => Eventually.of_forall fun y => ?_)
    simp only [Finset.sum_apply, R]
  -- everything is smooth in the parameter and the inputs together
  have joint : ∀ᶠ i in H, ∀ t ∈ Icc (0 : ℝ) 1, ∀ h, ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ComplexSpace d => E h (i, p.1) p.2) (t, X i) := by
    have uS := eventually_segments.mp (tame 0).smooth
    filter_upwards [uS, smooth, eventually_all.mpr fun l => (dir l 0).smooth, eventually_all.mpr fun r => (small r 0).smooth]
      with i a b g f t ht h
    have second {f : ComplexSpace d → ℂ} (hf : SmoothAt f (X i)) :
        ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ComplexSpace d => f p.2) (t, X i) := hf.comp (t, X i) contDiffAt_snd
    have point : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ComplexSpace d => segmentPoint φ j δ i p.1 p.2) (t, X i) :=
      contDiffAt_pi.mpr fun l => (second (b l)).add (contDiffAt_fst.smul (second (g l)))
    refine ContDiffAt.sum fun color _ => ContDiffAt.mul ?_ (contDiffAt_prod fun s _ => second (f (color s)))
    exact ((a t ht).wirtJet j (List.ofFn color)).comp (t, X i) point
  -- the derivative in the parameter is the next term up to the error
  have moves : ∀ᶠ i in H, ∀ t ∈ Icc (0 : ℝ) 1, ∀ h, ∀ᶠ y in 𝓝 (X i),
      fderiv ℝ (fun p : ℝ × ComplexSpace d => E h (i, p.1) p.2) (t, y) (1, 0) = E (h + 1) (i, t) y + R h (i, t) y := by
    have uS := eventually_segments.mp (tame 0).smooth
    have pS := eventually_segments.mp pointSmooth
    filter_upwards [uS, pS, joint] with i a b g t ht h
    have cont : ContinuousAt (segmentPoint φ j δ i t) (X i) := continuousAt_pi.mpr fun l => (b t ht l).continuousAt
    have diffs : ∀ᶠ y in 𝓝 (X i), ∀ color : Fin h → Fin q, DifferentiableAt ℝ (W h color i) (segmentPoint φ j δ i t y) :=
      eventually_all.mpr fun color => cont.eventually ((a t ht).wirtJet j (List.ofFn color)).near
    have jointNear : ∀ᶠ y in 𝓝 (X i), DifferentiableAt ℝ (fun p : ℝ × ComplexSpace d => E h (i, p.1) p.2) (t, y) := by
      have one : ContDiffAt ℝ 1 (fun p : ℝ × ComplexSpace d => E h (i, p.1) p.2) (t, X i) :=
        (g t ht h).of_le (by exact_mod_cast le_top)
      have near := one.eventually (by simp)
      have line : Tendsto (fun y : ComplexSpace d => (t, y)) (𝓝 (X i)) (𝓝 (t, X i)) :=
        Continuous.tendsto (by fun_prop) (X i)
      exact (line.eventually near).mono fun y hy => hy.differentiableAt (by simp)
    filter_upwards [diffs, jointNear] with y hy hj
    have inner : HasDerivAt (fun t' : ℝ => (t', y)) ((1 : ℝ), (0 : ComplexSpace d)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have here := (hj.hasFDerivAt.comp_hasDerivAt t inner).deriv
    have pointMoves : HasDerivAt (fun t' : ℝ => segmentPoint φ j δ i t' y) (direction j δ i y) t := by
      simpa [segmentPoint] using ((hasDerivAt_id t).smul_const (direction j δ i y)).const_add (φ i y)
    have terms (color : Fin h → Fin q) : HasDerivAt
        (fun t' : ℝ => W h color i (segmentPoint φ j δ i t' y) * ∏ s, δ (color s) i y)
        ((∑ r, (wirt (j r) (W h color i) (segmentPoint φ j δ i t y) * δ r i y +
          wirtBar (j r) (W h color i) (segmentPoint φ j δ i t y) * (starRingEnd ℂ) (δ r i y))) * ∏ s, δ (color s) i y) t := by
      refine HasDerivAt.mul_const ?_ _
      rw [← fderiv_direction (segmentPoint φ j δ i t y) j fun r => δ r i y]
      exact (hy color).hasFDerivAt.comp_hasDerivAt t pointMoves
    have total := (HasDerivAt.fun_sum (u := Finset.univ) fun color _ => terms color).deriv
    have eq := here.symm.trans total
    rw [eq]
    simp only [E, R]
    simp only [Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [← (Fin.consEquiv fun _ : Fin (h + 1) => Fin q).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun color _ => ?_
    have word : List.ofFn (Fin.consEquiv (fun _ : Fin (h + 1) => Fin q) (r, color)) = r :: List.ofFn color := by
      rw [List.ofFn_succ]
      rfl
    have prod : ∏ s, δ (Fin.consEquiv (fun _ : Fin (h + 1) => Fin q) (r, color) s) i y = δ r i y * ∏ s, δ (color s) i y := by
      rw [Fin.prod_univ_succ]
      rfl
    simp only [W, word, prod]
    change _ = wirt (j r) (wirtJet j (List.ofFn color) (u i)) (segmentPoint φ j δ i t y) * _
    ring
  -- the scalar Taylor formula for every derivative word
  let F (i : I) (y : ComplexSpace d) : ℂ := E 0 (i, 1) y - ∑ h ∈ Finset.range K, (1 / (h.factorial : ℂ)) * E h (i, 0) y
  have endpoints : ∀ᶠ i in H, ∀ t ∈ Icc (0 : ℝ) 1, ∀ h, SmoothAt (E h (i, t)) (X i) := by
    filter_upwards [joint] with i a t ht h
    exact (a t ht h).comp (X i) (contDiffAt_const.prodMk contDiffAt_id)
  have result : JetOrder H Λ X N (K * c) F := by
    refine ⟨?_, fun w hw M' hM => ?_⟩
    · filter_upwards [endpoints] with i a
      exact (a 1 ⟨zero_le_one, le_rfl⟩ 0).sub (ContDiffAt.sum fun h _ =>
        contDiffAt_const.mul (a 0 ⟨le_rfl, zero_le_one⟩ h))
    obtain ⟨M'', h1, h2⟩ := exists_between hM
    have top := eventually_segments.mp ((hE K N).word w hw M'' h2)
    have errors : ∀ᶠ i in H, ∀ h ∈ Finset.range K, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖complexIndependentJet w (R h (i, t)) (X i)‖ ≤ Real.exp (-M'' * Λ i) :=
      (Finset.eventually_all _).mpr fun h _ => eventually_segments.mp ((hR h N (M'' + 1)).word w hw M'' (by linarith))
    have smoothR : ∀ᶠ i in H, ∀ h ∈ Finset.range K, ∀ t ∈ Icc (0 : ℝ) 1, SmoothAt (R h (i, t)) (X i) :=
      (Finset.eventually_all _).mpr fun h _ => eventually_segments.mp (hR h 0 0).smooth
    filter_upwards [top, errors, smoothR, joint, moves, endpoints, absorb large (1 + K) h1] with i a b g f mv ends fin
    have additive {f g : ComplexSpace d → ℂ} (hf : SmoothAt f (X i)) (hg : SmoothAt g (X i)) :
        complexIndependentJet w (f + g) (X i) = complexIndependentJet w f (X i) + complexIndependentJet w g (X i) := by
      have general (w : List (ComplexDerivativeSlot d)) : ∀ f g : ComplexSpace d → ℂ, SmoothAt f (X i) → SmoothAt g (X i) →
          complexIndependentJet w (f + g) (X i) = complexIndependentJet w f (X i) + complexIndependentJet w g (X i) := by
        induction w using List.reverseRecOn with
        | nil => exact fun _ _ _ _ => rfl
        | append_singleton w s ih =>
          intro f g hf hg
          simp only [jet_concat]
          rw [(jet_congr (slotD_add hf hg s) w).self_of_nhds]
          exact ih _ _ (hf.slotD s) (hg.slotD s)
      exact general w f g hf hg
    have scaled (a : ℂ) {f : ComplexSpace d → ℂ} (hf : SmoothAt f (X i)) :
        complexIndependentJet w (fun y => a * f y) (X i) = a * complexIndependentJet w f (X i) := by
      have general (w : List (ComplexDerivativeSlot d)) : ∀ f : ComplexSpace d → ℂ, SmoothAt f (X i) →
          complexIndependentJet w (fun y => a * f y) (X i) = a * complexIndependentJet w f (X i) := by
        induction w using List.reverseRecOn with
        | nil => exact fun _ _ => rfl
        | append_singleton w s ih =>
          intro f hf
          simp only [jet_concat]
          have : slotD s (fun y => a * f y) =ᶠ[𝓝 (X i)] fun y => a * slotD s f y := by
            filter_upwards [slotD_mul (f := fun _ => a) contDiffAt_const hf s] with y hy
            refine hy.trans ?_
            simp [slotD_const]
          rw [(jet_congr this w).self_of_nhds]
          exact ih _ (hf.slotD s)
      exact general w f hf
    have key := chain_remainder K (fun h t => complexIndependentJet w (E h (i, t)) (X i))
      (fun h t => complexIndependentJet w (R h (i, t)) (X i)) (C := Real.exp (-M'' * Λ i)) (fun h hh t ht => by
        have := jet_parameter (f t ht h) w
        rw [(jet_congr (mv t ht h) w).self_of_nhds] at this
        rw [← additive (ends t ht (h + 1)) (g h (Finset.mem_range.mpr hh) t ht)]
        exact this) a fun h hh => b h (Finset.mem_range.mpr hh)
    have value : complexIndependentJet w (F i) (X i) = complexIndependentJet w (E 0 (i, 1)) (X i) -
        ∑ h ∈ Finset.range K, (1 / (h.factorial : ℂ)) * complexIndependentJet w (E h (i, 0)) (X i) := by
      have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have sums (n : ℕ) : SmoothAt (fun y => ∑ h ∈ Finset.range n, (1 / (h.factorial : ℂ)) * E h (i, 0) y) (X i) ∧
          complexIndependentJet w (fun y => ∑ h ∈ Finset.range n, (1 / (h.factorial : ℂ)) * E h (i, 0) y) (X i) =
            ∑ h ∈ Finset.range n, (1 / (h.factorial : ℂ)) * complexIndependentJet w (E h (i, 0)) (X i) := by
        induction n with
        | zero =>
          refine ⟨by simpa using contDiffAt_const, ?_⟩
          have := scaled 0 (f := fun _ => 0) contDiffAt_const
          simpa using this
        | succ n ih =>
          have term : SmoothAt (fun y => (1 / (n.factorial : ℂ)) * E n (i, 0) y) (X i) :=
            contDiffAt_const.mul (ends 0 zero n)
          have split : (fun y => ∑ h ∈ Finset.range (n + 1), (1 / (h.factorial : ℂ)) * E h (i, 0) y) =
              (fun y => ∑ h ∈ Finset.range n, (1 / (h.factorial : ℂ)) * E h (i, 0) y) +
                fun y => (1 / (n.factorial : ℂ)) * E n (i, 0) y := by
            funext y
            simp only [Finset.sum_range_succ, Pi.add_apply]
          rw [split, Finset.sum_range_succ]
          refine ⟨ih.1.add term, ?_⟩
          rw [additive ih.1 term, ih.2, scaled _ (ends 0 zero n)]
      have minus : F i = E 0 (i, 1) + fun y => (-1 : ℂ) * ∑ h ∈ Finset.range K, (1 / (h.factorial : ℂ)) * E h (i, 0) y := by
        funext y
        simp only [F, Pi.add_apply]
        ring
      rw [minus, additive (ends 1 ⟨zero_le_one, le_rfl⟩ 0) (contDiffAt_const.mul (sums K).1), scaled _ (sums K).1, (sums K).2]
      ring
    rw [value]
    exact key.trans fin
  refine result.congr (Eventually.of_forall fun i => Eventually.of_forall fun y => ?_)
  simp only [F, E, W]
  have first : ∑ color : Fin 0 → Fin q, wirtJet j (List.ofFn color) (u i) (segmentPoint φ j δ i 1 y) *
      ∏ s, δ (color s) i y = u i (segmentPoint φ j δ i 1 y) := by
    rw [Fintype.sum_unique]
    simp [wirtJet]
  have start : segmentPoint φ j δ i 0 y = φ i y := by
    simp [segmentPoint]
  rw [first, start]

#print axioms segment_taylor

end Hilbert16.CleanRoom.Series
