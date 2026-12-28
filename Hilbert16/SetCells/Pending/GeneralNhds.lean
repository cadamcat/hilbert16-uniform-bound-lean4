import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.AnalyticDefs
/-!
# Generality of bounded order is an open condition
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

open Filter
open scoped Topology

private theorem deriv_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x y : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • y)) :
    deriv (fun (s : ℝ) ↦ f (x + s • y)) t = fderiv ℝ f (x + t • y) y := by
  have hg : Differentiable ℝ (fun (s : ℝ) ↦ (x + s • y)) := by fun_prop
  convert fderiv_comp_deriv t hf hg.differentiableAt
  · simp
  · simpa using (deriv_smul_const (x := t) differentiableAt_id y).symm

private noncomputable def dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x y

private lemma dirDeriv_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x y : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (dirDeriv y f) x := by
  have h1 : AnalyticAt ℝ (fderiv ℝ f) x := AnalyticAt.fderiv hf
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ y
  exact (L.analyticAt (fderiv ℝ f x)).comp h1

private lemma dirDeriv_iterate_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (hf : AnalyticOnNhd ℝ f U)
    (y : E) (k : ℕ) :
    AnalyticOnNhd ℝ ((dirDeriv y)^[k] f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact dirDeriv_analytic (ih x hx)

private lemma iteratedDeriv_shift (f : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun (s : ℝ) => f (t + s)) 0 = iteratedDeriv k f t := by
  have h := congr_fun (iteratedDeriv_comp_const_add k f t) 0
  simpa only [add_zero] using h

private lemma iteratedDeriv_at_zero_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℝ f U) (y : E) (k : ℕ) :
    ∀ w ∈ U, iteratedDeriv k (fun (s : ℝ) => f (w + s • y)) 0 = ((dirDeriv y)^[k] f) w := by
  induction k with
  | zero =>
    intro w _
    simp only [iteratedDeriv_zero, zero_smul, add_zero, Function.iterate_zero, id_eq]
  | succ k ih =>
    intro w hw
    have hline_cont : Continuous (fun (t : ℝ) => w + t • y) := by fun_prop
    have hpre : (fun (t : ℝ) => w + t • y) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
      apply hline_cont.continuousAt.preimage_mem_nhds
      have h0 : w + (0 : ℝ) • y = w := by simp
      rw [h0]
      exact hU.mem_nhds hw
    have heq : (fun (t : ℝ) => iteratedDeriv k (fun (s : ℝ) => f (w + s • y)) t) =ᶠ[𝓝 (0 : ℝ)]
        fun (t : ℝ) => ((dirDeriv y)^[k] f) (w + t • y) := by
      filter_upwards [hpre] with t ht
      have hwt : w + t • y ∈ U := ht
      have h1 := ih (w + t • y) hwt
      have h2 : (fun (s : ℝ) => f (w + t • y + s • y)) = fun (s : ℝ) => (fun (u : ℝ) => f (w + u • y)) (t + s) := by
        ext s
        simp only [add_smul, add_assoc]
      rw [h2, iteratedDeriv_shift (fun (u : ℝ) => f (w + u • y)) k t] at h1
      exact h1
    rw [iteratedDeriv_succ]
    have hderiv_eq : deriv (iteratedDeriv k (fun (s : ℝ) => f (w + s • y))) 0 =
        deriv (fun (t : ℝ) => ((dirDeriv y)^[k] f) (w + t • y)) 0 :=
      EventuallyEq.deriv_eq heq
    rw [hderiv_eq]
    have hdiff : DifferentiableAt ℝ ((dirDeriv y)^[k] f) (w + (0 : ℝ) • y) := by
      simp only [zero_smul, add_zero]
      exact (dirDeriv_iterate_analyticOnNhd hf y k w hw).differentiableAt
    have hstep := deriv_comp_add_smul (t := 0) hdiff
    simp only [zero_smul, add_zero] at hstep
    rw [Function.iterate_succ_apply', dirDeriv]
    exact hstep

private def eN {N : ℕ} : Space (N + 1) := Pi.single (Fin.last N) 1

private lemma snoc_init_add_eq {N : ℕ} (w : Space (N + 1)) (t : ℝ) :
    Fin.snoc (Fin.init w) (w (Fin.last N) + t) = w + t • eN := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [eN]
  · simp [eN]; rfl

private lemma analyticAt_slice {N : ℕ} {F : Space (N + 1) → ℝ} {w : Space (N + 1)}
    (hF : AnalyticAt ℝ F w) :
    AnalyticAt ℝ (fun t : ℝ => F (Fin.snoc (Fin.init w) (w (Fin.last N) + t))) 0 := by
  have hline : AnalyticAt ℝ (fun t : ℝ => Fin.snoc (Fin.init w) (w (Fin.last N) + t)) 0 := by
    apply AnalyticAt.pi
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact analyticAt_const.add analyticAt_id
    · simp only [Fin.snoc_castSucc]
      exact analyticAt_const
  have h0eq : (fun t : ℝ => Fin.snoc (Fin.init w) (w (Fin.last N) + t)) 0 = w := by
    show Fin.snoc (Fin.init w) (w (Fin.last N) + 0) = w
    rw [add_zero, Fin.snoc_init_self]
  have hFw : AnalyticAt ℝ F ((fun t : ℝ => Fin.snoc (Fin.init w) (w (Fin.last N) + t)) 0) := by
    rw [h0eq]
    exact hF
  exact AnalyticAt.comp hFw hline

/-- If an analytic function is general in the last variable of order at most
`e` at `m`, it is so at every point of a neighborhood of `m`.
Source: refs/lion-rolin-1997-aif-1583.txt:590–596 (il existe un polydisque centré en
`m` en tout point duquel `F` est `y`-générale d'ordre au plus `d`).

Sketch. The order at `m` is some `k ≤ e`, so the `k`-th derivative in the last
variable of `F` is nonzero at `m` (`analyticOrderAt` of the restriction to the
vertical line). That derivative is continuous jointly near `m` (`F` is
analytic, hence smooth), so it is nonzero on a neighborhood `W`; at each
point of `W` the restriction to the vertical line has a nonzero `k`-th
derivative, so its order is at most `k ≤ e`. -/
theorem yGeneralLE_nhds {N e : ℕ} {F : Space (N + 1) → ℝ} {m : Space (N + 1)}
    (hF : AnalyticAt ℝ F m) (hm : yGeneralLE F m e) :
    ∃ W : Set (Space (N + 1)), IsOpen W ∧ m ∈ W ∧ ∀ w ∈ W, yGeneralLE F w e := by
  obtain ⟨U', hU'mem, hF_on⟩ := hF.exists_mem_nhds_analyticOnNhd
  obtain ⟨U, hUU', hUopen, hmU⟩ := mem_nhds_iff.mp hU'mem
  have hFU : AnalyticOnNhd ℝ F U := fun x hx => hF_on x (hUU' hx)
  have hline_eq (w : Space (N + 1)) :
      (fun t : ℝ => F (Fin.snoc (Fin.init w) (w (Fin.last N) + t))) =
      (fun t : ℝ => F (w + t • eN)) := by
    ext t
    rw [snoc_init_add_eq]
  have han_m : AnalyticAt ℝ (fun t : ℝ => F (Fin.snoc (Fin.init m) (m (Fin.last N) + t))) 0 :=
    analyticAt_slice hF
  have hord_m : analyticOrderAt (fun t : ℝ => F (Fin.snoc (Fin.init m) (m (Fin.last N) + t))) 0 ≤ (e : ℕ∞) :=
    hm
  have hexists_k : ∃ k ≤ e, iteratedDeriv k (fun t : ℝ => F (Fin.snoc (Fin.init m) (m (Fin.last N) + t))) 0 ≠ 0 := by
    by_contra! hzero
    have hle : ((e + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun t : ℝ => F (Fin.snoc (Fin.init m) (m (Fin.last N) + t))) 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han_m]
      intro i hi
      exact hzero i (Nat.le_of_lt_succ hi)
    have hcontra : ((e + 1 : ℕ) : ℕ∞) ≤ (e : ℕ∞) := hle.trans hord_m
    norm_cast at hcontra
    exact Nat.not_succ_le_self e hcontra
  obtain ⟨k, hke, hknz⟩ := hexists_k
  rw [hline_eq m] at hknz
  have hiter_m := iteratedDeriv_at_zero_eq hUopen hFU eN k m hmU
  have hDkm_nz : ((dirDeriv eN)^[k] F) m ≠ 0 := by
    rwa [← hiter_m]
  let Dk := (dirDeriv eN)^[k] F
  have hDk_on : AnalyticOnNhd ℝ Dk U := dirDeriv_iterate_analyticOnNhd hFU eN k
  have hDk_cont : ContinuousOn Dk U := fun x hx => (hDk_on x hx).continuousAt.continuousWithinAt
  let W := U ∩ Dk ⁻¹' {0}ᶜ
  have hWopen : IsOpen W := hDk_cont.isOpen_inter_preimage hUopen isOpen_compl_singleton
  have hmW : m ∈ W := ⟨hmU, hDkm_nz⟩
  refine ⟨W, hWopen, hmW, fun w hw => ?_⟩
  have hwU : w ∈ U := hw.1
  have hw_nz : Dk w ≠ 0 := hw.2
  have hiter_w := iteratedDeriv_at_zero_eq hUopen hFU eN k w hwU
  have hiter_w_nz : iteratedDeriv k (fun t : ℝ => F (w + t • eN)) 0 ≠ 0 := by
    rwa [hiter_w]
  have han_w : AnalyticAt ℝ (fun t : ℝ => F (Fin.snoc (Fin.init w) (w (Fin.last N) + t))) 0 :=
    analyticAt_slice (hFU w hwU)
  rw [hline_eq w] at han_w
  show analyticOrderAt (fun t : ℝ => F (Fin.snoc (Fin.init w) (w (Fin.last N) + t))) 0 ≤ (e : ℕ∞)
  rw [hline_eq w]
  by_contra! hgt
  have hle_order : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun t : ℝ => F (w + t • eN)) 0 := by
    cases hord : analyticOrderAt (fun (t : ℝ) => F (w + t • eN)) 0 with
    | top => exact le_top
    | coe n =>
      have hgt' : (e : ℕ∞) < (n : ℕ∞) := by
        rw [← hord]
        exact hgt
      norm_cast at hgt' ⊢
      omega
  have hzero_k : iteratedDeriv k (fun t : ℝ => F (w + t • eN)) 0 = 0 := by
    have hiff := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han_w).mp hle_order
    exact hiff k (Nat.lt_succ_self k)
  exact hiter_w_nz hzero_k

end Hilbert16.SetCells.Reduced
