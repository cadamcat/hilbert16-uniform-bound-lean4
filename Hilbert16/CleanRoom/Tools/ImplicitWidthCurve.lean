import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.CleanRoom.Tools.StrictCurveTopTerm
/-! # The transverse jet of an actual implicit thickness equation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Function
open scoped Topology ContDiff

/-- The derivative of a product with the affine thickness parameter
contains just the current derivative and the preceding derivative. -/
theorem iteratedDeriv_mul_parameter (f : ℝ → ℝ) (u : ℝ) (q : ℕ)
    (smooth : ContDiffAt ℝ (q+1 : ℕ) f 0) :
    iteratedDeriv (q+1) (fun t => f t * (u+t)) 0 =
      u * iteratedDeriv (q+1) f 0 + (q+1 : ℕ) * iteratedDeriv q f 0 := by
  have param : ContDiffAt ℝ (q+1 : ℕ) (fun t : ℝ => u+t) 0 := contDiffAt_const.add contDiffAt_id
  rw [iteratedDeriv_fun_mul smooth param,Finset.sum_range_succ,Finset.sum_range_succ]
  have rest : (∑ i ∈ Finset.range q, ((q+1).choose i : ℝ) * iteratedDeriv i f 0 *
      iteratedDeriv (q+1-i) (fun t : ℝ => u+t) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hl := Finset.mem_range.mp hi
    rw [iteratedDeriv_const_add (by omega : 0 < q+1-i),iteratedDeriv_fun_id_zero,if_neg (by omega)]
    ring
  rw [rest]
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right, Nat.sub_self, iteratedDeriv_zero,
    add_zero, Nat.choose_self, Nat.cast_one, one_mul,Nat.choose_succ_self_right,zero_add]
  rw [iteratedDeriv_const_add (by decide : 0 < 1),iteratedDeriv_fun_id_zero,if_pos rfl]
  push_cast
  ring

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

set_option maxHeartbeats 2500000 in
/-- On the width scale the implicit transverse equation has linear
jet one and all higher normalized jets zero. The other coordinates
of the curve have vanishing normalized derivatives, while all
positive derivatives of the strict width vanish at the actual
base points. -/
theorem implicit_width_curve_jets (f : A → ℝ) (g : ℕ → ℝ → A) (h : ℕ → ℝ → ℝ)
    (σ u : ℕ → ℝ) (v : A) (order : ℕ) (pos : ∀ a, 0 < σ a)
    (decay : Tendsto σ atTop (𝓝 0)) (u₀ : ℝ) (uLimit : Tendsto u atTop (𝓝 u₀))
    (fSmooth : ∀ a, ContDiffAt ℝ order f (g a 0))
    (gSmooth : ∀ a, ContDiffAt ℝ order (g a) 0)
    (equation : ∀ a, h a =ᶠ[𝓝 0] fun t => f (g a t) * (u a+t))
    (value : Tendsto (fun a => f (g a 0)/σ a) atTop (𝓝 1))
    (width : ∀ q, 0 < q → q ≤ order →
      Tendsto (fun a => iteratedFDeriv ℝ q f (g a 0)) atTop (𝓝 0))
    (other : ∀ q, 0 < q → q ≤ order → Tendsto (fun a => (σ a)⁻¹ •
      (iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • v)) atTop (𝓝 0)) :
    ∀ q, 0 < q → q ≤ order →
      Tendsto (fun a => iteratedDeriv q (h a) 0 / σ a) atTop (𝓝 (if q=1 then 1 else 0)) ∧
      Tendsto (fun a => iteratedDeriv q (f ∘ g a) 0 / σ a) atTop (𝓝 0) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq bound
    let H (d : ℕ) (a : ℕ) := iteratedDeriv d (h a) 0 / σ a
    let W (d : ℕ) (a : ℕ) := iteratedDeriv d (f ∘ g a) 0 / σ a
    let limits (d : ℕ) := (if d=1 then (1:ℝ) else 0) • v
    have lower (d : ℕ) (hd : 0 < d) (lt : d < q) :
        Tendsto (fun a => (σ a)⁻¹ • iteratedDeriv d (g a) 0) atTop (𝓝 (limits d)) := by
      have hx := (ih d lt hd (lt.le.trans bound)).1
      have hsum := (other d hd (lt.le.trans bound)).add (hx.smul_const v)
      rw [zero_add] at hsum
      refine hsum.congr fun a => ?_
      change (σ a)⁻¹ • (iteratedDeriv d (g a) 0 - iteratedDeriv d (h a) 0 • v) +
        H d a • v = _
      rw [smul_sub,smul_smul]
      simp only [H,div_eq_mul_inv,mul_comm (σ a)⁻¹]
      abel
    obtain ⟨c,err,cLimit,errLimit,top⟩ := strict_composite_top_term f g σ
      (fun a => iteratedDeriv q (h a) 0) v q hq pos decay
      (fun a => (fSmooth a).of_le (by exact_mod_cast bound))
      (fun a => (gSmooth a).of_le (by exact_mod_cast bound))
      (fun d hd le => width d hd (le.trans bound)) limits lower (other q hq bound)
    have prev : Tendsto (W (q-1)) atTop (𝓝 (if q=1 then 1 else 0)) := by
      by_cases one : q=1
      · subst q
        simpa [W,iteratedDeriv_zero] using value
      · have d : 0 < q-1 := by omega
        simpa only [one,if_false,W] using (ih (q-1) (by omega) d (by omega)).2
    have recurrence (a : ℕ) : H q a = u a * W q a + (q : ℝ) * W (q-1) a := by
      have eq := (equation a).iteratedDeriv_eq q
      have smooth : ContDiffAt ℝ q (f ∘ g a) 0 :=
        ((fSmooth a).comp _ (gSmooth a)).of_le (by exact_mod_cast bound)
      obtain ⟨d,rfl⟩ : ∃ d, q=d+1 := ⟨q-1,by omega⟩
      change iteratedDeriv (d+1) (h a) 0 = iteratedDeriv (d+1) (fun t => (f ∘ g a) t * (u a+t)) 0 at eq
      rw [iteratedDeriv_mul_parameter (f ∘ g a) (u a) d smooth] at eq
      simp only [H,W,Nat.add_sub_cancel_right]
      rw [eq]
      push_cast
      ring
    have top' (a : ℕ) : W q a = c a * H q a + err a := top a
    have relation (a : ℕ) : (1-u a*c a) * H q a = u a*err a + (q:ℝ)*W (q-1) a := by
      have h := recurrence a
      rw [top' a] at h
      linarith
    have denominator : Tendsto (fun a => 1-u a*c a) atTop (𝓝 1) := by
      simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub (uLimit.mul cLimit)
    have numerator : Tendsto (fun a => u a*err a + (q:ℝ)*W (q-1) a) atTop
        (𝓝 (if q=1 then 1 else 0)) := by
      have h := (uLimit.mul errLimit).add (prev.const_mul (q:ℝ))
      by_cases one : q=1 <;> simp [one] at h ⊢ <;> exact h
    have hlim : Tendsto (H q) atTop (𝓝 (if q=1 then 1 else 0)) := by
      have quotient := numerator.div denominator one_ne_zero
      simp only [div_one] at quotient
      apply quotient.congr' ?_
      filter_upwards [denominator.eventually_ne one_ne_zero] with a ha
      change (u a*err a + (q:ℝ)*W (q-1) a) / (1-u a*c a) = H q a
      exact (div_eq_iff ha).mpr ((relation a).symm.trans (mul_comm _ _))
    refine ⟨hlim,?_⟩
    have result : Tendsto (fun a => c a * H q a + err a) atTop (𝓝 0) := by
      simpa only [zero_mul,zero_add] using (cLimit.mul hlim).add errLimit
    exact result.congr fun a => (top' a).symm

#print axioms iteratedDeriv_mul_parameter
#print axioms implicit_width_curve_jets

end Hilbert16.CleanRoom
