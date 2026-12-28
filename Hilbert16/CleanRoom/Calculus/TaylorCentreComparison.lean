import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
/-! # Taylor centres of two real curves with one complex value

Two real curves that take the same complex value at the height `v` differ by a multiple of
`w ^ 2 + v ^ 2`. The Taylor polynomial of a product with this factor vanishes at `i v` up to
its two highest coefficients. Consequently the Taylor centres of a function along the two
curves differ by the full power of the height, with a coefficient that is small when the
curves move slowly.
Source: `04-calculus.tex:664–669,825–855,927–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

private theorem realJet_eq (a : ℕ) (f : ℝ → ℂ) : realJet a f = iteratedDeriv a f :=
  iteratedDeriv_eq_iterate.symm

private theorem iteratedDeriv_ofReal (a : ℕ) :
    iteratedDeriv a (fun w : ℝ => (w : ℂ)) 0 = if a = 1 then 1 else 0 := by
  match a with
  | 0 => simp
  | a + 1 =>
    have first : deriv (fun w : ℝ => (w : ℂ)) = fun _ => 1 := by
      funext w
      exact Complex.ofRealCLM.hasDerivAt.deriv.trans (by simp)
    rw [iteratedDeriv_succ', first]
    match a with
    | 0 => simp
    | a + 1 => simp [iteratedDeriv_const]

private theorem jet_id_mul {E : ℝ → ℂ} {a : ℕ} (smooth : ContDiffAt ℝ a E 0) :
    iteratedDeriv a (fun w : ℝ => (w : ℂ) * E w) 0 = a * iteratedDeriv (a - 1) E 0 := by
  have identity : ContDiffAt ℝ a (fun w : ℝ => (w : ℂ)) 0 := Complex.ofRealCLM.contDiff.contDiffAt
  rw [iteratedDeriv_fun_mul identity smooth]
  match a with
  | 0 => simp
  | a + 1 =>
    rw [Finset.sum_eq_single 1]
    · simp [iteratedDeriv_ofReal]
    · intro i _ different
      simp [iteratedDeriv_ofReal, different]
    · intro absent
      exact absurd (Finset.mem_range.mpr (by omega)) absent

/-- The jets at the origin of a product with `w ^ 2 + v ^ 2`. -/
theorem iteratedDeriv_quadratic_mul {E : ℝ → ℂ} (v : ℝ) {a : ℕ} (smooth : ContDiffAt ℝ a E 0) :
    iteratedDeriv a (fun w : ℝ => ((w : ℂ) ^ 2 + (v : ℂ) ^ 2) * E w) 0 =
      (a : ℂ) * ((a - 1 : ℕ) : ℂ) * iteratedDeriv (a - 2) E 0 + (v : ℂ) ^ 2 * iteratedDeriv a E 0 := by
  have identity : ContDiffAt ℝ a (fun w : ℝ => (w : ℂ)) 0 := Complex.ofRealCLM.contDiff.contDiffAt
  have once : ContDiffAt ℝ a (fun w : ℝ => (w : ℂ) * E w) 0 := identity.mul smooth
  have split : (fun w : ℝ => ((w : ℂ) ^ 2 + (v : ℂ) ^ 2) * E w) =
      (fun w : ℝ => (w : ℂ) * ((w : ℂ) * E w)) + fun w : ℝ => (v : ℂ) ^ 2 * E w := by
    funext w
    simp only [Pi.add_apply]
    ring
  rw [split, iteratedDeriv_add (identity.mul once) (contDiffAt_const.mul smooth), jet_id_mul once,
    iteratedDeriv_const_mul_field]
  congr 1
  rcases Nat.eq_zero_or_pos a with rfl | positive
  · simp
  · have lower : ContDiffAt ℝ ((a - 1 : ℕ) : ℕ∞ω) E 0 := smooth.of_le (by exact_mod_cast Nat.sub_le a 1)
    rw [jet_id_mul lower, show a - 1 - 1 = a - 2 by omega]
    ring

/-- The Taylor sum of the product jets telescopes to its two highest coefficients. -/
theorem quadratic_taylor_sum (e : ℕ → ℂ) (v : ℝ) (N : ℕ) :
    ∑ a ∈ Finset.range (N + 2), (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) *
        ((a : ℂ) * ((a - 1 : ℕ) : ℂ) * e (a - 2) + (v : ℂ) ^ 2 * e a) =
      (v : ℂ) ^ 2 * ((Complex.I * (v : ℂ)) ^ N / (N.factorial : ℂ) * e N +
        (Complex.I * (v : ℂ)) ^ (N + 1) / ((N + 1).factorial : ℂ) * e (N + 1)) := by
  induction N with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have cancel : (Complex.I * (v : ℂ)) ^ (N + 2) / ((N + 2).factorial : ℂ) *
        (((N + 2 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ)) =
          -((v : ℂ) ^ 2 * ((Complex.I * (v : ℂ)) ^ N / (N.factorial : ℂ))) := by
      have square : (Complex.I * (v : ℂ)) ^ (N + 2) = -((v : ℂ) ^ 2 * (Complex.I * (v : ℂ)) ^ N) := by
        rw [pow_add, mul_pow Complex.I (v : ℂ) 2, Complex.I_sq]
        ring
      have n0 : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
      have n1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.succ_ne_zero
      have n2 : ((N + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (N + 1).succ_ne_zero
      have fact : ((N + 2).factorial : ℂ) = ((N + 2 : ℕ) : ℂ) * (((N + 1 : ℕ) : ℂ) * (N.factorial : ℂ)) := by
        rw [Nat.factorial_succ (N + 1), Nat.factorial_succ N]
        push_cast
        ring
      rw [square, fact]
      field_simp
    have term : (Complex.I * (v : ℂ)) ^ (N + 2) / ((N + 2).factorial : ℂ) *
        (((N + 2 : ℕ) : ℂ) * ((N + 2 - 1 : ℕ) : ℂ) * e (N + 2 - 2) + (v : ℂ) ^ 2 * e (N + 2)) =
          -((v : ℂ) ^ 2 * ((Complex.I * (v : ℂ)) ^ N / (N.factorial : ℂ))) * e N +
            (v : ℂ) ^ 2 * ((Complex.I * (v : ℂ)) ^ (N + 2) / ((N + 2).factorial : ℂ) * e (N + 2)) := by
      rw [show N + 2 - 1 = N + 1 by omega, show N + 2 - 2 = N by omega, mul_add, ← mul_assoc, cancel]
      ring
    rw [show N + 1 + 1 = N + 2 by omega] at *
    rw [term]
    ring

/-- The Taylor polynomial at `i v` of a product with `w ^ 2 + v ^ 2` is as small as the next
power of the height. Source: `04-calculus.tex:825–855`. -/
theorem realTaylor_quadratic_mul_le {E : ℝ → ℂ} {v ε : ℝ} {N : ℕ} (smooth : ContDiffAt ℝ (N + 1 : ℕ) E 0)
    (short : |v| ≤ 1) (low : ‖iteratedDeriv N E 0‖ ≤ ε) (high : ‖iteratedDeriv (N + 1) E 0‖ ≤ ε) :
    ‖realTaylor (N + 1) (fun w : ℝ => ((w : ℂ) ^ 2 + (v : ℂ) ^ 2) * E w) 0 v‖ ≤
      2 * ε * |v| ^ (N + 2) := by
  have positive : 0 ≤ ε := (norm_nonneg _).trans low
  have total : realTaylor (N + 1) (fun w : ℝ => ((w : ℂ) ^ 2 + (v : ℂ) ^ 2) * E w) 0 v =
      (v : ℂ) ^ 2 * ((Complex.I * (v : ℂ)) ^ N / (N.factorial : ℂ) * iteratedDeriv N E 0 +
        (Complex.I * (v : ℂ)) ^ (N + 1) / ((N + 1).factorial : ℂ) * iteratedDeriv (N + 1) E 0) := by
    rw [← quadratic_taylor_sum (fun a => iteratedDeriv a E 0) v N]
    unfold realTaylor
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [realJet_eq, iteratedDeriv_quadratic_mul v (smooth.of_le (by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp ha)))]
  have factor (a : ℕ) (e : ℂ) (he : ‖e‖ ≤ ε) :
      ‖(Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) * e‖ ≤ |v| ^ a * ε := by
    have denominator : (1 : ℝ) ≤ a.factorial := by exact_mod_cast Nat.factorial_pos a
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    exact mul_le_mul (div_le_self (pow_nonneg (abs_nonneg _) _) denominator) he (norm_nonneg _)
      (pow_nonneg (abs_nonneg _) _)
  rw [total, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have sum := (norm_add_le _ _).trans (add_le_add (factor N _ low) (factor (N + 1) _ high))
  have next : |v| ^ (N + 1) ≤ |v| ^ N := pow_le_pow_of_le_one (abs_nonneg _) short (Nat.le_succ N)
  calc
    _ ≤ |v| ^ 2 * (|v| ^ N * ε + |v| ^ (N + 1) * ε) := mul_le_mul_of_nonneg_left sum (by positivity)
    _ ≤ |v| ^ 2 * (|v| ^ N * ε + |v| ^ N * ε) := by gcongr
    _ = 2 * ε * |v| ^ (N + 2) := by ring

/-- For a function smooth in two real variables, a time jet at the origin is differentiated in
the parameter under the jet. -/
theorem hasDerivAt_parameter_jet (a : ℕ) {g : ℝ × ℝ → ℂ} {l : ℝ} (smooth : ContDiffAt ℝ ∞ g (l, 0)) :
    HasDerivAt (fun s => iteratedDeriv a (fun w => g (s, w)) 0)
      (iteratedDeriv a (fun w => deriv (fun s => g (s, w)) l) 0) l := by
  induction a generalizing g with
  | zero =>
    simp only [iteratedDeriv_zero]
    have inner : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) l := (hasDerivAt_id l).prodMk (hasDerivAt_const _ _)
    exact ((smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt l inner).differentiableAt.hasDerivAt
  | succ a ih =>
    let g' : ℝ × ℝ → ℂ := fun p => deriv (fun w => g (p.1, w)) p.2
    have near : ∀ᶠ p in 𝓝 (l, (0 : ℝ)), ContDiffAt ℝ 2 g p :=
      (show ContDiffAt ℝ 2 g (l, 0) from by exact_mod_cast contDiffAt_infty.mp smooth 2).eventually (by simp)
    have space (p : ℝ × ℝ) (hp : ContDiffAt ℝ 2 g p) :
        HasDerivAt (fun w => g (p.1, w)) (fderiv ℝ g p (0, 1)) p.2 := by
      have inner : HasDerivAt (fun w : ℝ => (p.1, w)) (0, 1) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact (hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2 inner
    have time (p : ℝ × ℝ) (hp : ContDiffAt ℝ 2 g p) :
        HasDerivAt (fun s => g (s, p.2)) (fderiv ℝ g p (1, 0)) p.1 := by
      have inner : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      exact (hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1 inner
    have first : g' =ᶠ[𝓝 (l, 0)] fun p => fderiv ℝ g p (0, 1) := near.mono fun p hp => (space p hp).deriv
    have smooth' : ContDiffAt ℝ ∞ g' (l, 0) :=
      (((smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).congr_of_eventuallyEq first
    have step := ih smooth'
    have left (s : ℝ) : iteratedDeriv (a + 1) (fun w => g (s, w)) 0 = iteratedDeriv a (fun w => g' (s, w)) 0 := by
      rw [iteratedDeriv_succ']
    have mixed : ∀ᶠ p in 𝓝 (l, (0 : ℝ)),
        deriv (fun w => deriv (fun s => g (s, w)) p.1) p.2 = deriv (fun s => g' (s, p.2)) p.1 := by
      have twice : ∀ᶠ p in 𝓝 (l, (0 : ℝ)), ∀ᶠ r in 𝓝 p, ContDiffAt ℝ 2 g r := eventually_eventually_nhds.mpr near
      filter_upwards [near, twice] with p hp around
      have second : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
        ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have vertical : HasDerivAt (fun w : ℝ => (p.1, w)) (0, 1) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have horizontal : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      have alongTime : (fun w => deriv (fun s => g (s, w)) p.1) =ᶠ[𝓝 p.2] fun w => fderiv ℝ g (p.1, w) (1, 0) :=
        (vertical.continuousAt.eventually around).mono fun w hw => (time (p.1, w) hw).deriv
      have alongSpace : (fun s => g' (s, p.2)) =ᶠ[𝓝 p.1] fun s => fderiv ℝ g (s, p.2) (0, 1) :=
        (horizontal.continuousAt.eventually around).mono fun s hs => (space (s, p.2) hs).deriv
      rw [alongTime.deriv_eq, alongSpace.deriv_eq]
      have h₁ : HasDerivAt (fun w => fderiv ℝ g (p.1, w) (1, 0)) (fderiv ℝ (fderiv ℝ g) p (0, 1) (1, 0)) p.2 := by
        have h := second.comp_hasDerivAt p.2 vertical
        simpa using h.clm_apply (hasDerivAt_const p.2 ((1, 0) : ℝ × ℝ))
      have h₂ : HasDerivAt (fun s => fderiv ℝ g (s, p.2) (0, 1)) (fderiv ℝ (fderiv ℝ g) p (1, 0) (0, 1)) p.1 := by
        have h := second.comp_hasDerivAt p.1 horizontal
        simpa using h.clm_apply (hasDerivAt_const p.1 ((0, 1) : ℝ × ℝ))
      rw [h₁.deriv, h₂.deriv]
      exact (hp.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)
    have slice : ContinuousAt (fun w : ℝ => (l, w)) 0 := by fun_prop
    have right : iteratedDeriv (a + 1) (fun w => deriv (fun s => g (s, w)) l) 0 =
        iteratedDeriv a (fun w => deriv (fun s => g' (s, w)) l) 0 := by
      rw [iteratedDeriv_succ']
      exact Filter.EventuallyEq.iteratedDeriv_eq a (slice.eventually mixed)
    rw [right]
    exact step.congr_of_eventuallyEq (Eventually.of_forall left)

/-- Along a homotopy whose velocity has the factor `w ^ 2 + v ^ 2` the Taylor centre at the
height `v` moves by at most the next power of the height.
Source: `04-calculus.tex:664–669,825–855`. -/
theorem realTaylor_homotopy_le {g : ℝ × ℝ → ℂ} {E : ℝ → ℝ → ℂ} {v ε : ℝ} {N : ℕ}
    (smooth : ∀ l ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ g (l, 0))
    (velocity : ∀ l ∈ Icc (0 : ℝ) 1, ∀ᶠ w in 𝓝 (0 : ℝ),
      deriv (fun s => g (s, w)) l = ((w : ℂ) ^ 2 + (v : ℂ) ^ 2) * E l w)
    (factor : ∀ l ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (N + 1 : ℕ) (E l) 0) (short : |v| ≤ 1)
    (low : ∀ l ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv N (E l) 0‖ ≤ ε)
    (high : ∀ l ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (N + 1) (E l) 0‖ ≤ ε) :
    ‖realTaylor (N + 1) (fun w => g (1, w)) 0 v - realTaylor (N + 1) (fun w => g (0, w)) 0 v‖ ≤
      2 * ε * |v| ^ (N + 2) := by
  have derivative (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => realTaylor (N + 1) (fun w => g (s, w)) 0 v)
        (realTaylor (N + 1) (fun w : ℝ => ((w : ℂ) ^ 2 + (v : ℂ) ^ 2) * E l w) 0 v) l := by
    have sum : HasDerivAt (fun s => ∑ a ∈ Finset.range (N + 1 + 1),
        (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) * iteratedDeriv a (fun w => g (s, w)) 0)
        (∑ a ∈ Finset.range (N + 1 + 1), (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) *
          iteratedDeriv a (fun w => deriv (fun s => g (s, w)) l) 0) l :=
      HasDerivAt.fun_sum fun a _ => (hasDerivAt_parameter_jet a (smooth l hl)).const_mul _
    convert sum using 1
    · funext s
      simp only [realTaylor, realJet_eq]
    · simp only [realTaylor, realJet_eq]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Filter.EventuallyEq.iteratedDeriv_eq a (velocity l hl)]
  have bound := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun l hl => (derivative l hl).hasDerivWithinAt)
    (fun l hl => realTaylor_quadratic_mul_le (factor l hl) short (low l hl) (high l hl))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa using bound

#print axioms iteratedDeriv_quadratic_mul
#print axioms quadratic_taylor_sum
#print axioms realTaylor_quadratic_mul_le
#print axioms hasDerivAt_parameter_jet
#print axioms realTaylor_homotopy_le

end Hilbert16.CleanRoom
