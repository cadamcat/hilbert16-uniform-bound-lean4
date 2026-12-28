import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.CleanRoom.Tools.NormalizedCurveJets
/-! # Changing a constant width normalization to the actual analytic width -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Function
open scoped Topology ContDiff

private theorem analytic_iterated_scalar {f : ℝ → ℝ} {a : ℝ}
    (h : AnalyticAt ℝ f a) (q : ℕ) : AnalyticAt ℝ (iteratedDeriv q f) a := by
  induction q with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ q ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- If the width divided by its selected scale has constant limiting
jet one, dividing the scalar by the actual width to the prescribed
power gives the same limiting finite jet as division by the
constant selected width. -/
theorem normalized_width_division (f w : ℕ → ℝ → ℝ) (σ : ℕ → ℝ)
    (p order : ℕ) (pos : ∀ a, 0 < σ a) (widthPos : ∀ a, 0 < w a 0)
    (fAn : ∀ a, AnalyticAt ℝ (f a) 0) (wAn : ∀ a, AnalyticAt ℝ (w a) 0)
    (γ : ℕ → ℝ)
    (value : Tendsto (fun a => w a 0 / σ a) atTop (𝓝 1))
    (width : ∀ q, 0 < q → q ≤ order → Tendsto (fun a => iteratedDeriv q (w a) 0 / σ a)
      atTop (𝓝 0))
    (scalar : ∀ q ≤ order, Tendsto (fun a => iteratedDeriv q (f a) 0 / σ a ^ p)
      atTop (𝓝 (γ q))) :
    ∀ q ≤ order, Tendsto (fun a => iteratedDeriv q (fun t => f a t / w a t ^ p) 0)
      atTop (𝓝 (γ q)) := by
  let F (a : ℕ) (t : ℝ) := f a t / σ a ^ p
  let W (a : ℕ) (t : ℝ) := w a t / σ a
  let invPow (t : ℝ) := (t ^ p)⁻¹
  let Q (a : ℕ) := invPow ∘ W a
  have invAn (t : ℝ) (ht : t ≠ 0) : AnalyticAt ℝ invPow t :=
    (analyticAt_id.pow p).inv (pow_ne_zero _ ht)
  have fSmooth (a : ℕ) : AnalyticAt ℝ (F a) 0 := (fAn a).div_const
  have wSmooth (a : ℕ) : AnalyticAt ℝ (W a) 0 := (wAn a).div_const
  have qSmooth (a : ℕ) : AnalyticAt ℝ (Q a) 0 :=
    (invAn (W a 0) (div_ne_zero (widthPos a).ne' (pos a).ne')).comp (wSmooth a)
  have Fjet (a q : ℕ) : iteratedDeriv q (F a) 0 = iteratedDeriv q (f a) 0 / σ a ^ p := by
    change iteratedDeriv q (fun t => f a t * (σ a ^ p)⁻¹) 0 = _
    rw [iteratedDeriv_mul_const_field]
    rfl
  have Wjet (a q : ℕ) : iteratedDeriv q (W a) 0 = iteratedDeriv q (w a) 0 / σ a := by
    change iteratedDeriv q (fun t => w a t * (σ a)⁻¹) 0 = _
    rw [iteratedDeriv_mul_const_field]
    rfl
  have Qlimit (q : ℕ) (hq : q ≤ order) :
      Tendsto (fun a => iteratedDeriv q (Q a) 0) atTop (𝓝 (if q=0 then 1 else 0)) := by
    let δ (j : ℕ) := iteratedDeriv j invPow 1
    have result := normalized_iteratedDeriv_comp (fun _ => invPow) W (fun _ => 1) order q hq
      (fun _ => one_pos) (fun a => (invAn _ (div_ne_zero (widthPos a).ne' (pos a).ne')).contDiffAt)
      (fun a => (wSmooth a).contDiffAt) δ 0
      (fun j hj => by
        simp only [one_pow,div_one]
        exact (analytic_iterated_scalar (invAn 1 one_ne_zero) j).continuousAt.tendsto.comp value)
      (fun j hj le => by
        simp only [one_div,inv_one,div_one,ite_self]
        exact (width j hj (le.trans hq)).congr fun a => (Wjet a j).symm)
    have z : δ q * (0:ℝ)^q = if q=0 then 1 else 0 := by
      by_cases zero : q=0
      · subst q; simp [δ,invPow]
      · simp [zero]
    rw [z] at result
    simpa only [one_pow,div_one,Q] using result
  intro q hq
  have factor (a : ℕ) : (fun t => f a t / w a t ^ p) = F a * Q a := by
    funext t
    change f a t / w a t ^ p = f a t / σ a ^ p * ((w a t / σ a)^p)⁻¹
    rw [div_pow,inv_div]
    have hn : σ a ^ p ≠ 0 := pow_ne_zero _ (pos a).ne'
    by_cases hw : w a t ^ p = 0
    · simp [hw]
    · field_simp [hw,hn] <;> ring
  let term (j : ℕ) (a : ℕ) := (q.choose j : ℝ) * iteratedDeriv j (F a) 0 * iteratedDeriv (q-j) (Q a) 0
  let lim (j : ℕ) := (q.choose j : ℝ) * γ j * (if q-j=0 then 1 else 0)
  have each (j : ℕ) (hj : j ∈ Finset.range (q+1)) : Tendsto (term j) atTop (𝓝 (lim j)) := by
    have le : j ≤ q := by simpa using Finset.mem_range.mp hj
    have fj := (scalar j (le.trans hq)).congr fun a => (Fjet a j).symm
    exact ((fj.const_mul (q.choose j : ℝ)).mul (Qlimit (q-j) ((Nat.sub_le _ _).trans hq)))
  have total := tendsto_finsetSum (Finset.range (q+1)) each
  have limitEq : ∑ j ∈ Finset.range (q+1), lim j = γ q := by
    rw [Finset.sum_eq_single q]
    · simp [lim]
    · intro j hj ne
      have le := Finset.mem_range.mp hj
      have nz : q-j ≠ 0 := by omega
      simp [lim,nz]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  rw [limitEq] at total
  refine total.congr fun a => ?_
  rw [factor,iteratedDeriv_mul (fSmooth a).contDiffAt (qSmooth a).contDiffAt]

#print axioms normalized_width_division

end Hilbert16.CleanRoom
