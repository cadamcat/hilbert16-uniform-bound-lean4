import Mathlib.Analysis.SpecialFunctions.Exponential
import Hilbert16.AdditiveA.FiberParts
import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.Pending.FiberKernel
import Hilbert16.AdditiveA.Pending.FiberMajorantSum
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.LateralFieldAnalytic
import Hilbert16.AdditiveA.Pending.LateralPrimitive
import Hilbert16.AdditiveA.Pending.ParamTaylor
import Hilbert16.AdditiveA.Pending.PolyCoeffFacts
import Hilbert16.AdditiveA.Pending.PolyMajorant
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The fiber coefficients on one lateral polygon

The coefficients `t_m` (`m ≥ 2`) are defined recursively by the zero-data inverse at the
vertex opposite to the graph's: `t_m = e ^ (-(m-1) A) ∫ e ^ ((m-1) A) F_m`, with `A` the
primitive of the linearized slope vanishing at that vertex. On the vertex disk the
normalized coefficients `e ^ ((m-1) A) t_m`, and outside it the coefficients themselves,
are bounded by the majorant sequence; the factor `e ^ ((k-1) A)` produced by the
normalization of a product of `k` coefficients depends only on `k`.
Source: `06-additive.tex:236–245,356–364`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Polynomial
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem fiberPoly_coeff {X : Type*} (t : ℕ → X → ℂ) (m : ℕ) (x : X) (j : ℕ) :
    (fiberPoly t m x).coeff j = (if j = 1 then 1 else 0) + if j ∈ Finset.Ico 2 m then t j x else 0 := by
  unfold fiberPoly
  rw [coeff_add, coeff_X, finset_sum_coeff]
  congr 1
  · by_cases h : j = 1 <;> simp [h, eq_comm]
  · simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]

theorem majorantPoly_coeff (μ : ℕ → ℝ) (m : ℕ) (j : ℕ) :
    (majorantPoly μ m).coeff j = (if j = 1 then 1 else 0) + if j ∈ Finset.Ico 2 m then μ j else 0 := by
  unfold majorantPoly
  rw [coeff_add, coeff_X, finset_sum_coeff]
  congr 1
  · by_cases h : j = 1 <;> simp [h, eq_comm]
  · simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]

theorem fiberPoly_congr {X : Type*} {f g : ℕ → X → ℂ} {m : ℕ} (h : ∀ j < m, f j = g j) (x : X) :
    fiberPoly f m x = fiberPoly g m x := by
  unfold fiberPoly
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [h j (Finset.mem_Ico.mp hj).2]

theorem fiberForcing_congr {X : Type*} (c : ℕ → X → ℂ) {f g : ℕ → X → ℂ} {m : ℕ}
    (h : ∀ j < m, f j = g j) : fiberForcing c f m = fiberForcing c g m := by
  funext x
  unfold fiberForcing
  rw [fiberPoly_congr h x]

theorem analyticOnNhd_coeff_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P : E → ℂ[X]} (hP : ∀ j, AnalyticOnNhd ℂ (fun x => (P x).coeff j) U) :
    ∀ k j, AnalyticOnNhd ℂ (fun x => ((P x) ^ k).coeff j) U := by
  intro k
  induction k with
  | zero =>
    intro j
    simp only [pow_zero, coeff_one]
    exact analyticOnNhd_const
  | succ k ih =>
    intro j
    simp only [pow_succ, coeff_mul]
    exact Finset.analyticOnNhd_fun_sum _ (fun i _ => (ih i.1).mul (hP i.2))

theorem fiberPoly_comp {X : Type*} (t : ℕ → X → ℂ) (m : ℕ) (x : X) (l : ℂ) :
    (fiberPoly t m x).comp (Polynomial.C l * Polynomial.X) =
      Polynomial.C l * fiberPoly (fun j y => l ^ (j - 1) * t j y) m x := by
  unfold fiberPoly
  simp only [add_comp, X_comp, mul_add, Finset.mul_sum]
  congr 1
  rw [Polynomial.sum_comp]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
    simp only [mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    have hl : l ^ j = l * l ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    congr 2
    rw [hl]
    ring

theorem exp_one_fifteenth_le : Real.exp (1 / 15) ≤ 15 / 14 := by
  have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 15) (by norm_num) (by norm_num)
  have : (1 : ℝ) / (1 - 1 / 15) = 15 / 14 := by norm_num
  linarith

theorem norm_exp_le_of_norm_le {z : ℂ} {b : ℝ} (h : ‖z‖ ≤ b) : ‖Complex.exp z‖ ≤ Real.exp b := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans h)

/-- The fiber coefficients on one polygon: analytic, solving the triangular recursion with zero
data at the vertex opposite to the graph's, and bounded by the majorant sequence (globally up to
the factor `(15/14) ^ (m - 1)` from the vertex disk). Source: `06-additive.tex:236–245,356–364`. -/
theorem lateral_fiber_coefficients (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (ρ η : ℝ) (upper : Bool) (q R : ℝ) (hq : G.threshold < q)
    (hR : 4 * q < R) (hfield : LateralFieldRoom S G ρ η) {graph : AdditiveLateralPoint S → ℂ}
    (hg : AnalyticOnNhd ℂ graph (additiveAParameterDomain G S ρ η upper q R))
    (hgs : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R, ‖graph x‖ ≤ S.stateRadius / 128)
    {C : ℝ} (hC : 0 ≤ C)
    (hslope : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      ‖additiveALinearSlope G S upper q R x (graph x) - S.sign‖ ≤ 1 / 64)
    (hrem : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      ∀ y ∈ Metric.ball (0 : ℂ) (9 * S.stateRadius / 20),
        ‖fiberRemainder S G upper q R graph x y‖ ≤ C) :
    ∃ t : ℕ → AdditiveLateralPoint S → ℂ, (∀ x, t 0 x = graph x) ∧ (∀ x, t 1 x = 1) ∧
      (∀ m, AnalyticOnNhd ℂ (t m) (additiveAParameterDomain G S ρ η upper q R)) ∧
      (∀ m, 2 ≤ m → ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
        HasDerivAt (fun w => t m (x.1, w, x.2.2))
          (fiberForcing (fiberTaylor S G upper q R graph) t m x -
            ((m - 1 : ℕ) : ℂ) * additiveALinearSlope G S upper q R x (graph x) * t m x) x.2.1) ∧
      (∀ m, 2 ≤ m → ∀ z a, z ∈ G.innerRoom upper q R →
        a ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρ η R →
        t m (z, ((-S.sign * (G.factor * R) : ℝ) : ℂ), a) = 0) ∧
      (∀ m, 1 ≤ m → ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
        ‖t m x‖ ≤ (15 / 14) ^ (m - 1) *
          fiberMajorant 15 C (15 / 14 * (20 / (9 * S.stateRadius))) m) ∧
      (∀ m, 2 ≤ m → ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
        ‖fiberForcing (fiberTaylor S G upper q R graph) t m x‖ ≤ (15 / 14) ^ (m - 1) *
          fiberMajorant 15 C (15 / 14 * (20 / (9 * S.stateRadius))) m) := by
  classical
  set U := additiveAParameterDomain G S ρ η upper q R with hUdef
  set Ω := G.domain upper q R with hΩdef
  set Zr := G.innerRoom upper q R with hZr
  set Ar := radialProfileBox S.slow (complexify S.parameterCenter) ρ η R with hAr
  set σ : ℝ := S.sign with hσdef
  have hσ : σ = -1 ∨ σ = 1 := S.sign_choice
  set ε : ℝ := -σ with hεdef
  have hε : ε = -1 ∨ ε = 1 := by
    rcases hσ with h | h
    · right; rw [hεdef, h]; norm_num
    · left; rw [hεdef, h]
  set w₁ : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ) with hw₁
  set θ : ℝ := 15 / 14 * (20 / (9 * S.stateRadius)) with hθdef
  set μ := fiberMajorant 15 C θ with hμdef
  set c := fiberTaylor S G upper q R graph with hcdef
  set 𝔞 : AdditiveLateralPoint S → ℂ := fun x => additiveALinearSlope G S upper q R x (graph x)
    with h𝔞def
  have hrS := S.stateRadius_positive
  obtain ⟨hZopen, hΩopen, hAopen, -, -⟩ := lateral_field_analytic S G ρ η upper q R hq hR hfield
  have hUopen : IsOpen U := hZopen.prod (hΩopen.prod hAopen)
  obtain ⟨h𝔞an, hRan⟩ := fiber_remainder_analytic S G hG ρ η upper q R hq hR hfield hg hgs
  have hρ' : 0 < 9 * S.stateRadius / 20 := by positivity
  obtain ⟨hcan, hcbound, -⟩ := param_taylor (E := AdditiveLateralPoint S) hUopen hρ'
    (f := fiberRemainder S G upper q R graph)
    (hRan.mono (prod_mono subset_rfl (Metric.ball_subset_ball (by linarith)))) hrem
  -- the primitive with zero data at the opposite vertex
  have hprim := fun (f : AdditiveLateralPoint S → ℂ) (hf : AnalyticOnNhd ℂ f U) =>
    exists_lateral_primitive G hG upper q R hq hR ε hε (E := ComplexSpace
      (S.slow.count + 1 + S.ordinaryDimension)) hZopen hAopen (f := f) hf
  let Prim : (AdditiveLateralPoint S → ℂ) → AdditiveLateralPoint S → ℂ := fun f =>
    if hf : AnalyticOnNhd ℂ f U then Classical.choose (hprim f hf) else 0
  have hPrim : ∀ f, AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ (Prim f) U ∧
      (∀ x ∈ U, HasDerivAt (fun w => Prim f (x.1, w, x.2.2)) (f x) x.2.1) ∧
      ∀ z ∈ Zr, ∀ a ∈ Ar, Prim f (z, w₁, a) = 0 := by
    intro f hf
    have h := Classical.choose_spec (hprim f hf)
    simp only [Prim, dif_pos hf]
    exact h
  set A := Prim 𝔞 with hAdef
  obtain ⟨hAan, hAd, hA0⟩ := hPrim 𝔞 h𝔞an
  -- slices
  have hslice : ∀ x ∈ U, ∀ w ∈ Ω, ((x.1, w, x.2.2) : AdditiveLateralPoint S) ∈ U :=
    fun x hx w hw => ⟨hx.1, hw, hx.2.2⟩
  have hslice_cont : ∀ x : AdditiveLateralPoint S,
      Continuous (fun w : ℂ => ((x.1, w, x.2.2) : AdditiveLateralPoint S)) := fun x =>
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  -- the zero-data inverse of order k
  let Tk : ℕ → (AdditiveLateralPoint S → ℂ) → AdditiveLateralPoint S → ℂ := fun k F x =>
    Complex.exp (-((k : ℂ) * A x)) * Prim (fun y => Complex.exp ((k : ℂ) * A y) * F y) x
  have hexpA : ∀ k : ℂ, AnalyticOnNhd ℂ (fun y => Complex.exp (k * A y)) U := fun k y hy =>
    analyticAt_cexp.comp (analyticAt_const.mul (hAan y hy))
  have hTk_an : ∀ k F, AnalyticOnNhd ℂ F U → AnalyticOnNhd ℂ (Tk k F) U := by
    intro k F hF y hy
    have h1 := (hPrim _ (fun z hz => (hexpA (k : ℂ) z hz).mul (hF z hz))).1 y hy
    have h2 : AnalyticAt ℂ (fun y => Complex.exp (-((k : ℂ) * A y))) y := by
      have := hexpA (-(k : ℂ)) y hy
      simpa [neg_mul] using this
    exact h2.mul h1
  let step : ℕ → (ℕ → AdditiveLateralPoint S → ℂ) → AdditiveLateralPoint S → ℂ := fun n f =>
    if n = 0 then graph else if n = 1 then (fun _ => 1) else Tk (n - 1) (fiberForcing c f n)
  set t := strongSeq (0 : AdditiveLateralPoint S → ℂ) step with htdef
  have ht0 : t 0 = graph := by
    rw [htdef, strongSeq_eq]; simp [step]
  have ht1 : t 1 = fun _ => 1 := by
    rw [htdef, strongSeq_eq]; simp [step]
  have htn : ∀ n, 2 ≤ n → t n = Tk (n - 1) (fiberForcing c t n) := by
    intro n hn
    rw [htdef, strongSeq_eq]
    simp only [step, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega)]
    rw [fiberForcing_congr c (f := fun j => if j < n then strongSeq 0 step j else 0)
      (g := strongSeq 0 step) (fun j hj => by simp [hj])]
  -- analyticity of the forcing and of the coefficients
  have hforce_an : ∀ n, (∀ j < n, AnalyticOnNhd ℂ (t j) U) →
      AnalyticOnNhd ℂ (fiberForcing c t n) U := by
    intro n ih
    have hP : ∀ j, AnalyticOnNhd ℂ (fun x => (fiberPoly t n x).coeff j) U := by
      intro j
      simp only [fiberPoly_coeff]
      refine analyticOnNhd_const.add ?_
      by_cases hj : j ∈ Finset.Ico 2 n
      · simp only [hj, if_true]
        exact ih j (Finset.mem_Ico.mp hj).2
      · simp only [hj, if_false]
        exact analyticOnNhd_const
    unfold fiberForcing
    exact Finset.analyticOnNhd_fun_sum _ (fun k _ =>
      (hcan k).mul (analyticOnNhd_coeff_pow hP k n))
  have ht_an : ∀ n, AnalyticOnNhd ℂ (t n) U := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n
        · rw [ht0]; exact hg
        · rw [ht1]; exact analyticOnNhd_const
      · rw [htn n hn]
        exact hTk_an _ _ (hforce_an n ih)
  have hF_an : ∀ n, AnalyticOnNhd ℂ (fiberForcing c t n) U :=
    fun n => hforce_an n (fun j _ => ht_an j)
  -- the recursion and the zero data
  have hode : ∀ n, 2 ≤ n → ∀ x ∈ U, HasDerivAt (fun w => t n (x.1, w, x.2.2))
      (fiberForcing c t n x - ((n - 1 : ℕ) : ℂ) * 𝔞 x * t n x) x.2.1 := by
    intro n hn x hx
    set k : ℂ := ((n - 1 : ℕ) : ℂ)
    obtain ⟨-, hPd, -⟩ := hPrim (fun y => Complex.exp (k * A y) * fiberForcing c t n y)
      (fun z hz => (hexpA k z hz).mul (hF_an n z hz))
    have hAx := hAd x hx
    have he : HasDerivAt (fun w => Complex.exp (-(k * A (x.1, w, x.2.2))))
        (Complex.exp (-(k * A x)) * (-(k * 𝔞 x))) x.2.1 := by
      have := ((hAx.const_mul k).neg).cexp
      simpa [mul_comm] using this
    have hT := he.mul (hPd x hx)
    have hfun : (fun w => t n (x.1, w, x.2.2)) = fun w =>
        Complex.exp (-(k * A (x.1, w, x.2.2))) *
          Prim (fun y => Complex.exp (k * A y) * fiberForcing c t n y) (x.1, w, x.2.2) := by
      funext w; rw [htn n hn]
    rw [hfun]
    convert hT using 1
    have htx : t n x = Complex.exp (-(k * A x)) *
        Prim (fun y => Complex.exp (k * A y) * fiberForcing c t n y) x := by
      rw [htn n hn]
    rw [htx]
    have hexp : Complex.exp (-(k * A x)) * Complex.exp (k * A x) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    calc fiberForcing c t n x - k * 𝔞 x * (Complex.exp (-(k * A x)) *
          Prim (fun y => Complex.exp (k * A y) * fiberForcing c t n y) x)
        = Complex.exp (-(k * A x)) * (-(k * 𝔞 x)) *
            Prim (fun y => Complex.exp (k * A y) * fiberForcing c t n y) x +
          (Complex.exp (-(k * A x)) * Complex.exp (k * A x)) * fiberForcing c t n x := by
          rw [hexp]; ring
      _ = _ := by ring
  have hzero : ∀ n, 2 ≤ n → ∀ z a, z ∈ Zr → a ∈ Ar → t n (z, w₁, a) = 0 := by
    intro n hn z a hz ha
    obtain ⟨-, -, hP0⟩ := hPrim (fun y => Complex.exp (((n - 1 : ℕ) : ℂ) * A y) *
      fiberForcing c t n y) (fun z hz => (hexpA _ z hz).mul (hF_an n z hz))
    rw [htn n hn]
    show Complex.exp _ * _ = 0
    rw [hP0 z hz a ha, mul_zero]
  -- the kernel estimate on the slices
  have hker : ∀ n : ℕ, 1 ≤ n → ∀ F : AdditiveLateralPoint S → ℂ, AnalyticOnNhd ℂ F U →
      ∀ MB Mout : ℝ,
      (∀ y ∈ U, ‖y.2.1 - w₁‖ < 1 / 16 → ‖Complex.exp ((n : ℂ) * A y) * F y‖ ≤ MB) →
      (∀ y ∈ U, 0 ≤ (A y).re → ‖F y‖ ≤ Mout) → ∀ x ∈ U,
      (‖x.2.1 - w₁‖ < 1 / 16 → ‖A x‖ ≤ 1 / 15 ∧
        ‖Prim (fun y => Complex.exp ((n : ℂ) * A y) * F y) x‖ ≤ MB / 16) ∧
      (1 / 16 ≤ ‖x.2.1 - w₁‖ → 0 ≤ (A x).re ∧
        ‖Complex.exp (-((n : ℂ) * A x)) * Prim (fun y => Complex.exp ((n : ℂ) * A y) * F y) x‖ ≤
          15 * Mout / n) := by
    intro n hn F hF MB Mout hMB hMout x hx
    obtain ⟨-, hPd, hP0⟩ := hPrim (fun y => Complex.exp ((n : ℂ) * A y) * F y)
      (fun z hz => (hexpA _ z hz).mul (hF z hz))
    have hcast : (((n : ℝ)) : ℂ) = (n : ℂ) := Complex.ofReal_natCast n
    have hεc : ((ε : ℝ) : ℂ) = -((σ : ℝ) : ℂ) := by rw [hεdef]; push_cast; ring
    have hb := lateral_fiber_kernel_bound G hG upper q R hq hR (ε := ε) (k := (n : ℝ)) hε
      (by exact_mod_cast hn) (a := fun w => 𝔞 (x.1, w, x.2.2)) (A := fun w => A (x.1, w, x.2.2))
      (F := fun w => F (x.1, w, x.2.2))
      (H := fun w => Prim (fun y => Complex.exp ((n : ℂ) * A y) * F y) (x.1, w, x.2.2))
      (MB := MB) (Mout := Mout)
      (fun w hw => by
        rw [hεc, ← sub_eq_add_neg]
        exact hslope _ (hslice x hx w hw))
      (fun w hw => hAd _ (hslice x hx w hw))
      (hA0 x.1 hx.1 x.2.2 hx.2.2)
      ((hF.continuousOn).comp (hslice_cont x).continuousOn (fun w hw => hslice x hx w hw))
      (fun w hw => by
        rw [hcast]
        exact hPd _ (hslice x hx w hw))
      (hP0 x.1 hx.1 x.2.2 hx.2.2)
      (fun w hw hball => by
        rw [hcast]
        exact hMB _ (hslice x hx w hw) hball)
      (fun w hw hre => hMout _ (hslice x hx w hw) hre)
    rw [hcast] at hb
    exact ⟨fun h => hb.1 x.2.1 hx.2.1 h, fun h => hb.2 x.2.1 hx.2.1 h⟩
  have hAball : ∀ x ∈ U, ‖x.2.1 - w₁‖ < 1 / 16 → ‖A x‖ ≤ 1 / 15 := fun x hx h =>
    ((hker 1 le_rfl (fun _ => 0) analyticOnNhd_const 0 0 (fun y _ _ => by simp)
      (fun y _ _ => by simp) x hx).1 h).1
  have hAout : ∀ x ∈ U, 1 / 16 ≤ ‖x.2.1 - w₁‖ → 0 ≤ (A x).re := fun x hx h =>
    ((hker 1 le_rfl (fun _ => 0) analyticOnNhd_const 0 0 (fun y _ _ => by simp)
      (fun y _ _ => by simp) x hx).2 h).1
  -- the majorant sequence
  have hθnn : 0 ≤ θ := by rw [hθdef]; positivity
  obtain ⟨hμnn, -, hμ1, hμrec, -⟩ := fiberMajorant_facts (K := 15) (C := C) (θ := θ)
    (r := 0) (y := 0) (by norm_num) hC hθnn le_rfl le_rfl (by norm_num) (by norm_num)
  have hQnn : ∀ n j, 0 ≤ (majorantPoly μ n).coeff j := by
    intro n j
    rw [majorantPoly_coeff]
    have h1 : (0 : ℝ) ≤ if j = 1 then 1 else 0 := by split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ if j ∈ Finset.Ico 2 n then μ j else 0 := by
      split_ifs
      · exact hμnn j
      · exact le_rfl
    linarith
  have hQpow : ∀ n k j, 0 ≤ ((majorantPoly μ n) ^ k).coeff j := fun n =>
    (poly_majorant_facts.2.1 _ (hQnn n))
  have hexp15 : ∀ z : ℂ, ‖z‖ ≤ 1 / 15 → ∀ k : ℕ, ‖Complex.exp z ^ k‖ ≤ (15 / 14) ^ k := by
    intro z hz k
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_exp_le_of_norm_le hz).trans exp_one_fifteenth_le) k
  have hθk : ∀ k : ℕ, C / (9 * S.stateRadius / 20) ^ k * (15 / 14) ^ k = C * θ ^ k := by
    intro k
    have h9 : (9 * S.stateRadius) ≠ 0 := by positivity
    rw [hθdef, mul_pow, div_pow, div_pow, div_pow]
    field_simp
  -- the bound property of order n
  let Bd : ℕ → Prop := fun n =>
    (∀ x ∈ U, ‖x.2.1 - w₁‖ < 1 / 16 → ‖Complex.exp (((n - 1 : ℕ) : ℂ) * A x) * t n x‖ ≤ μ n) ∧
    (∀ x ∈ U, 1 / 16 ≤ ‖x.2.1 - w₁‖ → ‖t n x‖ ≤ μ n)
  have hpos_of : ∀ n, Bd n → ∀ x ∈ U, 0 ≤ (A x).re → ‖t n x‖ ≤ μ n := by
    intro n hB x hx hre
    rcases lt_or_ge ‖x.2.1 - w₁‖ (1 / 16) with h | h
    · have h1 := hB.1 x hx h
      have hsplit : t n x = Complex.exp (-(((n - 1 : ℕ) : ℂ) * A x)) *
          (Complex.exp (((n - 1 : ℕ) : ℂ) * A x) * t n x) := by
        rw [← mul_assoc, ← Complex.exp_add]; simp
      rw [hsplit, norm_mul]
      have hle : ‖Complex.exp (-(((n - 1 : ℕ) : ℂ) * A x))‖ ≤ 1 := by
        rw [Complex.norm_exp, ← Complex.ofReal_natCast, Complex.neg_re, Complex.re_ofReal_mul]
        apply Real.exp_le_one_iff.mpr
        have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc _ ≤ 1 * μ n := mul_le_mul hle h1 (norm_nonneg _) zero_le_one
        _ = μ n := one_mul _
    · exact hB.2 x hx h
  have hglob_of : ∀ n, Bd n → ∀ x ∈ U, ‖t n x‖ ≤ (15 / 14) ^ (n - 1) * μ n := by
    intro n hB x hx
    rcases lt_or_ge ‖x.2.1 - w₁‖ (1 / 16) with h | h
    · have h1 := hB.1 x hx h
      have hsplit : t n x = Complex.exp (-A x) ^ (n - 1) *
          (Complex.exp (((n - 1 : ℕ) : ℂ) * A x) * t n x) := by
        rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]; simp
      rw [hsplit, norm_mul]
      have hA' : ‖-A x‖ ≤ 1 / 15 := by rw [norm_neg]; exact hAball x hx h
      exact mul_le_mul (hexp15 _ hA' _) h1 (norm_nonneg _) (by positivity)
    · have h1 := hB.2 x hx h
      have : 1 ≤ (15 / 14 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
      nlinarith [hμnn n]
  -- the forcing of order n from the bounds of lower orders
  have hρ'inv : ∀ k : ℕ, C / (9 * S.stateRadius / 20) ^ k ≤ C * θ ^ k := by
    intro k
    rw [← hθk k]
    have : (0 : ℝ) ≤ C / (9 * S.stateRadius / 20) ^ k := by positivity
    have h1 : (1 : ℝ) ≤ (15 / 14) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hFbd : ∀ n, 2 ≤ n → (∀ j, 1 ≤ j → j < n → Bd j) →
      (∀ y ∈ U, 0 ≤ (A y).re → ‖fiberForcing c t n y‖ ≤
        ∑ k ∈ Finset.Icc 2 n, C * θ ^ k * ((majorantPoly μ n) ^ k).coeff n) ∧
      (∀ y ∈ U, ‖y.2.1 - w₁‖ < 1 / 16 →
        ‖Complex.exp (((n - 1 : ℕ) : ℂ) * A y) * fiberForcing c t n y‖ ≤
          ∑ k ∈ Finset.Icc 2 n, C * θ ^ k * ((majorantPoly μ n) ^ k).coeff n) := by
    intro n hn ih
    constructor
    · intro y hy hre
      have hmaj : ∀ j, ‖(fiberPoly t n y).coeff j‖ ≤ (majorantPoly μ n).coeff j := by
        intro j
        rw [fiberPoly_coeff, majorantPoly_coeff]
        by_cases hj : j ∈ Finset.Ico 2 n
        · have hj1 : j ≠ 1 := by have := (Finset.mem_Ico.mp hj).1; omega
          simp only [hj, if_true, hj1, if_false, zero_add]
          exact hpos_of j (ih j (by have := (Finset.mem_Ico.mp hj).1; omega)
            (Finset.mem_Ico.mp hj).2) y hy hre
        · simp only [hj, if_false, add_zero]
          split_ifs <;> simp
      unfold fiberForcing
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
      rw [norm_mul]
      exact mul_le_mul ((hcbound y hy k).trans (hρ'inv k))
        (poly_majorant_facts.1 _ _ hmaj k n) (norm_nonneg _) (by positivity)
    · intro y hy hball
      set l : ℂ := Complex.exp (A y) with hl
      have hl0 : l ≠ 0 := Complex.exp_ne_zero _
      have hlnorm : ‖l‖ ≤ 15 / 14 :=
        (norm_exp_le_of_norm_le (hAball y hy hball)).trans exp_one_fifteenth_le
      set s : ℕ → AdditiveLateralPoint S → ℂ := fun j z => l ^ (j - 1) * t j z with hsdef
      have hkey : ∀ k, 1 ≤ k → l ^ (n - 1) * ((fiberPoly t n y) ^ k).coeff n =
          l ^ (k - 1) * ((fiberPoly s n y) ^ k).coeff n := by
        intro k hk
        have h1 := (poly_coeff_facts (K := ℂ)).2 (fiberPoly t n y) l k n
        rw [fiberPoly_comp, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul] at h1
        apply mul_left_cancel₀ hl0
        calc l * (l ^ (n - 1) * ((fiberPoly t n y) ^ k).coeff n)
            = l ^ n * ((fiberPoly t n y) ^ k).coeff n := by
              rw [← mul_assoc, ← pow_succ']; congr 2; omega
          _ = l ^ k * ((fiberPoly s n y) ^ k).coeff n := h1.symm
          _ = l * (l ^ (k - 1) * ((fiberPoly s n y) ^ k).coeff n) := by
              rw [← mul_assoc, ← pow_succ']; congr 2; omega
      have hmaj : ∀ j, ‖(fiberPoly s n y).coeff j‖ ≤ (majorantPoly μ n).coeff j := by
        intro j
        rw [fiberPoly_coeff, majorantPoly_coeff]
        by_cases hj : j ∈ Finset.Ico 2 n
        · have hj1 : j ≠ 1 := by have := (Finset.mem_Ico.mp hj).1; omega
          simp only [hj, if_true, hj1, if_false, zero_add]
          have hB := (ih j (by have := (Finset.mem_Ico.mp hj).1; omega)
            (Finset.mem_Ico.mp hj).2).1 y hy hball
          rwa [Complex.exp_nat_mul] at hB
        · simp only [hj, if_false, add_zero]
          split_ifs <;> simp
      have hexpn : Complex.exp (((n - 1 : ℕ) : ℂ) * A y) = l ^ (n - 1) := Complex.exp_nat_mul _ _
      rw [hexpn]
      unfold fiberForcing
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [mul_left_comm, hkey k hk1, ← mul_assoc, norm_mul, norm_mul]
      have hlk : ‖l ^ (k - 1)‖ ≤ (15 / 14) ^ k := by
        rw [norm_pow]
        calc ‖l‖ ^ (k - 1) ≤ (15 / 14) ^ (k - 1) := pow_le_pow_left₀ (norm_nonneg _) hlnorm _
          _ ≤ (15 / 14) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      calc ‖c k y‖ * ‖l ^ (k - 1)‖ * ‖((fiberPoly s n y) ^ k).coeff n‖
          ≤ C / (9 * S.stateRadius / 20) ^ k * (15 / 14) ^ k *
              ((majorantPoly μ n) ^ k).coeff n :=
            mul_le_mul (mul_le_mul (hcbound y hy k) hlk (norm_nonneg _) (by positivity))
              (poly_majorant_facts.1 _ _ hmaj k n) (norm_nonneg _) (by positivity)
        _ = C * θ ^ k * ((majorantPoly μ n) ^ k).coeff n := by rw [hθk k]
  -- the bounds of all orders
  have hΦnn : ∀ n, 0 ≤ ∑ k ∈ Finset.Icc 2 n, C * θ ^ k * ((majorantPoly μ n) ^ k).coeff n :=
    fun n => Finset.sum_nonneg (fun k _ => by have := hQpow n k n; positivity)
  have hBd : ∀ n, 1 ≤ n → Bd n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn1
      rcases Nat.lt_or_ge n 2 with hn | hn
      · have hn' : n = 1 := by omega
        subst hn'
        have hμ1' : μ 1 = 1 := hμ1
        refine ⟨fun x _ _ => ?_, fun x _ _ => ?_⟩
        · rw [ht1, hμ1']; simp
        · rw [ht1, hμ1']; simp
      · obtain ⟨hFo, hFb⟩ := hFbd n hn (fun j hj1 hjn => ih j hjn hj1)
        set Φ := ∑ k ∈ Finset.Icc 2 n, C * θ ^ k * ((majorantPoly μ n) ^ k).coeff n with hΦ
        have hμn : μ n = 15 * Φ := hμrec n hn
        have hk := hker (n - 1) (by omega) (fiberForcing c t n) (hF_an n) Φ Φ hFb hFo
        have htx : ∀ x, t n x = Complex.exp (-(((n - 1 : ℕ) : ℂ) * A x)) *
            Prim (fun y => Complex.exp (((n - 1 : ℕ) : ℂ) * A y) * fiberForcing c t n y) x := by
          intro x; rw [htn n hn]
        refine ⟨fun x hx hball => ?_, fun x hx hout => ?_⟩
        · rw [htx x, ← mul_assoc, ← Complex.exp_add]
          simp only [add_neg_cancel, Complex.exp_zero, one_mul]
          have := ((hk x hx).1 hball).2
          have hΦ0 := hΦnn n
          rw [hμn]; linarith
        · rw [htx x]
          have h1 := ((hk x hx).2 hout).2
          have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
            have : 1 ≤ n - 1 := by omega
            exact_mod_cast this
          have hΦ0 := hΦnn n
          have : 15 * Φ / ((n - 1 : ℕ) : ℝ) ≤ 15 * Φ :=
            div_le_self (by positivity) hn1
          rw [hμn]; linarith
  refine ⟨t, fun x => by rw [ht0], fun x => by rw [ht1], ht_an, hode, hzero,
    fun m hm x hx => hglob_of m (hBd m hm) x hx, fun m hm x hx => ?_⟩
  obtain ⟨hFo, hFb⟩ := hFbd m hm (fun j hj1 _ => hBd j hj1)
  have hμm : μ m = 15 * ∑ k ∈ Finset.Icc 2 m, C * θ ^ k * ((majorantPoly μ m) ^ k).coeff m :=
    hμrec m hm
  have hΦ0 := hΦnn m
  have hpow : 1 ≤ (15 / 14 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
  rcases lt_or_ge ‖x.2.1 - w₁‖ (1 / 16) with h | h
  · have h1 := hFb x hx h
    have hsplit : fiberForcing c t m x = Complex.exp (-A x) ^ (m - 1) *
        (Complex.exp (((m - 1 : ℕ) : ℂ) * A x) * fiberForcing c t m x) := by
      rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]; simp
    rw [hsplit, norm_mul]
    have hA' : ‖-A x‖ ≤ 1 / 15 := by rw [norm_neg]; exact hAball x hx h
    calc _ ≤ (15 / 14) ^ (m - 1) * ∑ k ∈ Finset.Icc 2 m,
          C * θ ^ k * ((majorantPoly μ m) ^ k).coeff m :=
          mul_le_mul (hexp15 _ hA' _) h1 (norm_nonneg _) (by positivity)
      _ ≤ (15 / 14) ^ (m - 1) * μ m := by
          rw [hμm]; gcongr; linarith
  · have h1 := hFo x hx (hAout x hx h)
    rw [hμm]
    nlinarith

end Hilbert16.AdditiveA
