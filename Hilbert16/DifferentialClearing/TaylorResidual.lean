import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.Jump
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorBounds
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorData
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
/-!
# Piecewise Taylor residual estimates

Finite jumps are removed by their Taylor polynomials at the selected seams.
-/

noncomputable section

namespace Hilbert16.DifferentialClearing

open Set Filter MeasureTheory intervalIntegral
open scoped ContDiff

universe u

variable {q seams N : ℕ}

open Hilbert16.Blueprint

/-- The Taylor polynomial contributed by one derivative jump. -/
def seamPolynomial (D : PiecewiseTaylorData q seams N) (j : Fin seams) :
    ℝ → ComplexSpace q := fun t =>
  ∑ a ∈ Finset.range N,
    ((t - D.cut (j.val + 1)) ^ a / (a.factorial : ℝ)) • D.jump j a

/-- Indices of seams that have already been crossed on the `i`th interval. -/
def seamIndex (i : Fin (seams + 1))
    (j : Fin i.val) : Fin seams :=
  ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩

/-- The sum of all jump polynomials from earlier seams. -/
def seamCorrection (D : PiecewiseTaylorData q seams N) (i : Fin (seams + 1)) :
    ℝ → ComplexSpace q :=
  fun t => ∑ j : Fin i.val, seamPolynomial D (seamIndex i j) t

/-- The residual after removing the jumps already crossed. -/
def adjustedResidual (D : PiecewiseTaylorData q seams N) (i : Fin (seams + 1)) :
    ℝ → ComplexSpace q := D.residual i - seamCorrection D i

theorem derivIterate_succ {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (a : ℕ) (f : ℝ → F) :
    deriv^[a + 1] f = deriv^[a] (deriv f) := by
  rfl

theorem derivIterate_add {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (a b : ℕ) (f : ℝ → F) :
    deriv^[b] ((deriv^[a]) f) = deriv^[a + b] f := by
  calc
    deriv^[b] ((deriv^[a]) f) = deriv^[b + a] f := by
      rw [← Function.iterate_add_apply]
    _ = deriv^[a + b] f := by rw [Nat.add_comm]

theorem contDiffAt_derivIterate {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n a : ℕ} {f : ℝ → F} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (ha : a ≤ n) :
    ContDiffAt ℝ (n - a : ℕ) (deriv^[a] f) x := by
  induction a generalizing n f with
  | zero => simpa using hf
  | succ a ih =>
    have hn : 0 < n := by omega
    have hleft : a + 1 ≤ n := by omega
    have hf' : ContDiffAt ℝ (n - 1 : ℕ) (deriv f) x := by
      apply hf.derivWithin
      exact_mod_cast (show n - 1 + 1 ≤ n by omega)
    have hrec := ih (n := n - 1) (f := deriv f) hf' (by omega)
    rw [derivIterate_succ]
    have hNat : n - (a + 1) = (n - 1) - a := by omega
    simpa [hNat] using hrec

theorem seamPolynomial_jet (D : PiecewiseTaylorData q seams N) (j : Fin seams)
    (a : ℕ) (ha : a < N) :
    residualCurveJet a (seamPolynomial D j) (D.cut (j.val + 1)) = D.jump j a := by
  classical
  change deriv^[a] (seamPolynomial D j) (D.cut (j.val + 1)) = _
  rw [← iteratedDeriv_eq_iterate]
  change iteratedDeriv a
    (fun t => ∑ b ∈ Finset.range N,
      ((t - D.cut (j.val + 1)) ^ b / (b.factorial : ℝ)) • D.jump j b)
    (D.cut (j.val + 1)) = _
  have hsmul (b : ℕ) :
      iteratedDeriv a
          (fun t : ℝ => ((t - D.cut (j.val + 1)) ^ b / (b.factorial : ℝ)) • D.jump j b)
          (D.cut (j.val + 1)) =
        iteratedDeriv a
          (fun t : ℝ => (t - D.cut (j.val + 1)) ^ b / (b.factorial : ℝ))
          (D.cut (j.val + 1)) • D.jump j b := by
    exact iteratedDeriv_smul_const (by fun_prop) _
  rw [iteratedDeriv_fun_sum]
  · simp_rw [hsmul, iteratedDeriv_div_const]
    rw [Finset.sum_eq_single a]
    · have hpow :
          iteratedDeriv a (fun t : ℝ => (t - D.cut (j.val + 1)) ^ a)
            (D.cut (j.val + 1)) = a.factorial := by
        change iteratedDeriv a (fun t : ℝ => (fun z : ℝ => z ^ a)
          (t - D.cut (j.val + 1))) (D.cut (j.val + 1)) = _
        rw [iteratedDeriv_comp_sub_const (n := a) (f := fun z : ℝ => z ^ a)
          (s := D.cut (j.val + 1))]
        simp only [sub_self]
        simp [iteratedDeriv_pow, Nat.descFactorial_self]
      have hfac : (a.factorial : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero a
      rw [hpow, div_self hfac, one_smul]
    · intro b hb hba
      have hpow :
          iteratedDeriv a (fun t : ℝ => (t - D.cut (j.val + 1)) ^ b)
            (D.cut (j.val + 1)) = 0 := by
        change iteratedDeriv a (fun t : ℝ => (fun z : ℝ => z ^ b)
          (t - D.cut (j.val + 1))) (D.cut (j.val + 1)) = _
        rw [iteratedDeriv_comp_sub_const (n := a) (f := fun z : ℝ => z ^ b)
          (s := D.cut (j.val + 1))]
        simp only [sub_self]
        rw [iteratedDeriv_pow]
        by_cases hlt : b < a
        · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        · have hab : a < b := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hba)
          simp [Nat.ne_of_gt (Nat.sub_pos_of_lt hab)]
      simp [hpow]
    · simp [ha]
  · intro b hb
    fun_prop

theorem seamPolynomial_nth_deriv_zero (D : PiecewiseTaylorData q seams N)
    (j : Fin seams) (t : ℝ) :
    residualCurveJet N (seamPolynomial D j) t = 0 := by
  classical
  change deriv^[N] (seamPolynomial D j) t = 0
  rw [← iteratedDeriv_eq_iterate]
  change iteratedDeriv N
    (fun x => ∑ b ∈ Finset.range N,
      ((x - D.cut (j.val + 1)) ^ b / (b.factorial : ℝ)) • D.jump j b) t = 0
  have hsmul (b : ℕ) :
      iteratedDeriv N
          (fun x : ℝ => ((x - D.cut (j.val + 1)) ^ b / (b.factorial : ℝ)) • D.jump j b)
          t =
        iteratedDeriv N
          (fun x : ℝ => (x - D.cut (j.val + 1)) ^ b / (b.factorial : ℝ))
          t • D.jump j b := by
    exact iteratedDeriv_smul_const (by fun_prop) _
  rw [iteratedDeriv_fun_sum]
  · apply Finset.sum_eq_zero
    intro b hb
    have hbN : b < N := Finset.mem_range.mp hb
    have hshift :
        iteratedDeriv N (fun x : ℝ => (x - D.cut (j.val + 1)) ^ b) t =
          b.descFactorial N * (t - D.cut (j.val + 1)) ^ (b - N) := by
      change iteratedDeriv N (fun x : ℝ => (fun z : ℝ => z ^ b)
        (x - D.cut (j.val + 1))) t = _
      rw [iteratedDeriv_comp_sub_const (n := N) (f := fun z : ℝ => z ^ b)
        (s := D.cut (j.val + 1))]
      dsimp
      rw [iteratedDeriv_pow]
    rw [hsmul, iteratedDeriv_div_const, hshift,
      Nat.descFactorial_eq_zero_iff_lt.mpr hbN]
    simp
  · intro b hb
    fun_prop

theorem seamCorrection_smooth (D : PiecewiseTaylorData q seams N)
    (i : Fin (seams + 1)) (s : Set ℝ) :
    ContDiffOn ℝ N (seamCorrection D i) s := by
  unfold seamCorrection seamPolynomial
  fun_prop

theorem adjustedResidual_smooth (D : PiecewiseTaylorData q seams N)
    (i : Fin (seams + 1)) :
    ContDiffOn ℝ N (adjustedResidual D i) (D.room i) := by
  rw [adjustedResidual]
  exact (D.smooth i).sub (seamCorrection_smooth D i (D.room i))

theorem taylor_integral_remainder_norm_bound {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} {f : ℝ → F} {a b C : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ (k + 1) f (Icc a b))
    (hderiv : ∀ s ∈ Icc a b,
      ‖iteratedDerivWithin (k + 1) f (Icc a b) s‖ ≤ C) :
    ‖f b - taylorWithinEval f k (Icc a b) a b‖ ≤
      C * (b - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hTaylor := taylor_integral_remainder (f := f) (x := b) (x₀ := a) (n := k)
    (by simpa [uIcc_of_le hab] using hf)
  have hTaylor' : f b - taylorWithinEval f k (Icc a b) a b =
      ∫ s in a..b,
        ((b - s) ^ k / (k.factorial : ℝ)) •
          iteratedDerivWithin (k + 1) f (Icc a b) s := by
    simpa [uIcc_of_le hab] using hTaylor
  rw [hTaylor']
  let g : ℝ → ℝ := fun s => C * (b - s) ^ k / (k.factorial : ℝ)
  have hg : IntervalIntegrable g volume a b := by
    change IntervalIntegrable (fun s : ℝ => C * (b - s) ^ k / (k.factorial : ℝ)) volume a b
    apply Continuous.intervalIntegrable
    fun_prop
  have hpoint : ∀ᵐ s ∂volume, s ∈ Ioc a b →
      ‖((b - s) ^ k / (k.factorial : ℝ)) •
          iteratedDerivWithin (k + 1) f (Icc a b) s‖ ≤ g s := by
    filter_upwards with s hs
    have hcoeff : 0 ≤ (b - s) ^ k / (k.factorial : ℝ) := by
      apply div_nonneg
      · exact pow_nonneg (sub_nonneg.mpr hs.2) _
      · positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
    dsimp [g]
    calc
      (b - s) ^ k / (k.factorial : ℝ) *
          ‖iteratedDerivWithin (k + 1) f (Icc a b) s‖ ≤
        (b - s) ^ k / (k.factorial : ℝ) * C :=
          mul_le_mul_of_nonneg_left (hderiv s (Ioc_subset_Icc_self hs)) hcoeff
      _ = C * (b - s) ^ k / (k.factorial : ℝ) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hab hpoint hg
  have hEval : ∫ s in a..b, g s = C * (b - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    dsimp [g]
    calc
      ∫ s in a..b, C * (b - s) ^ k / (k.factorial : ℝ) =
          (C / (k.factorial : ℝ)) * ∫ s in a..b, (b - s) ^ k := by
            rw [show (fun s : ℝ => C * (b - s) ^ k / (k.factorial : ℝ)) =
              fun s => (C / (k.factorial : ℝ)) * (b - s) ^ k by
                funext s
                ring]
            rw [intervalIntegral.integral_const_mul]
      _ = (C / (k.factorial : ℝ)) * ∫ s in 0..(b - a), s ^ k := by
            congr 1
            simpa only [sub_self] using
              (intervalIntegral.integral_comp_sub_left
                (a := a) (b := b) (f := fun x : ℝ => x ^ k) b)
      _ = C * (b - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [integral_pow]
            rw [Nat.factorial_succ]
            push_cast
            field_simp
            simp
  rw [hEval] at hnorm
  exact hnorm

theorem factorial_binomial_sum (m : ℕ) (C c d : ℝ) :
    (∑ r ∈ Finset.range m,
      C * c ^ (m - r) * d ^ r /
        ((r.factorial : ℝ) * ((m - r).factorial : ℝ))) +
      C * d ^ m / (m.factorial : ℝ) =
    C * (c + d) ^ m / (m.factorial : ℝ) := by
  have hsum :
      (∑ r ∈ Finset.range m,
        C * c ^ (m - r) * d ^ r /
          ((r.factorial : ℝ) * ((m - r).factorial : ℝ))) =
        (C / (m.factorial : ℝ)) *
          ∑ r ∈ Finset.range m, (m.choose r : ℝ) * c ^ (m - r) * d ^ r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrle : r ≤ m := Finset.mem_range.mp hr |>.le
    have hchoose := Nat.choose_mul_factorial_mul_factorial hrle
    have hchoose' : (m.choose r : ℝ) * (r.factorial : ℝ) *
        ((m - r).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast hchoose
    have hfac1 : (r.factorial : ℝ) ≠ 0 := by positivity
    have hfac2 : ((m - r).factorial : ℝ) ≠ 0 := by positivity
    have hfacm : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac1, hfac2, hfacm]
    rw [← hchoose']
    ring
  have hbinom :
      (c + d) ^ m =
        (∑ r ∈ Finset.range m, (m.choose r : ℝ) * c ^ (m - r) * d ^ r) + d ^ m := by
    rw [show c + d = d + c by ring, add_pow, Finset.sum_range_succ]
    simp [mul_comm, mul_assoc]
  rw [hsum]
  rw [hbinom]
  field_simp

/-- The derivative correction already accumulated by the crossed seams. -/
def seamCorrectionJet (D : PiecewiseTaylorData q seams N) (i : Fin (seams + 1))
    (a : ℕ) : ℝ → ComplexSpace q :=
  fun t => ∑ j : Fin i.val, residualCurveJet a (seamPolynomial D (seamIndex i j)) t

theorem seamCorrection_jet (D : PiecewiseTaylorData q seams N)
    (i : Fin (seams + 1)) (a : ℕ) (t : ℝ) :
    residualCurveJet a (seamCorrection D i) t = seamCorrectionJet D i a t := by
  change deriv^[a] (seamCorrection D i) t = _
  rw [← iteratedDeriv_eq_iterate]
  unfold seamCorrection seamCorrectionJet
  rw [iteratedDeriv_fun_sum]
  · simp [residualCurveJet, ← iteratedDeriv_eq_iterate]
  · intro j hj
    change ContDiffAt ℝ a (fun t => ∑ b ∈ Finset.range N,
      ((t - D.cut ((seamIndex i j).val + 1)) ^ b / (b.factorial : ℝ)) •
        D.jump (seamIndex i j) b) t
    fun_prop

theorem seamCorrectionJet_succ (D : PiecewiseTaylorData q seams N)
    (i : Fin seams) (a : ℕ) (ha : a < N) :
    seamCorrectionJet D i.succ a (D.cut (i.val + 1)) =
      seamCorrectionJet D i.castSucc a (D.cut (i.val + 1)) + D.jump i a := by
  unfold seamCorrectionJet
  change
    (∑ j : Fin (i.val + 1),
      residualCurveJet a (seamPolynomial D (seamIndex i.succ j)) (D.cut (i.val + 1))) =
    (∑ j : Fin i.val,
      residualCurveJet a (seamPolynomial D (seamIndex i.castSucc j)) (D.cut (i.val + 1))) +
      D.jump i a
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, seamIndex]
  rw [seamPolynomial_jet D i a ha]

theorem adjustedResidual_jet (D : PiecewiseTaylorData q seams N)
    (i : Fin (seams + 1)) (a : ℕ) (ha : a ≤ N) {t : ℝ}
    (ht : t ∈ D.room i) :
    residualCurveJet a (adjustedResidual D i) t =
      residualCurveJet a (D.residual i) t - seamCorrectionJet D i a t := by
  have hres : ContDiffAt ℝ a (D.residual i) t := by
    exact ((D.smooth i t ht).of_le (by exact_mod_cast ha)).contDiffAt
      ((D.room_open i).mem_nhds ht)
  have hcorr : ContDiffAt ℝ a (seamCorrection D i) t := by
    exact ((seamCorrection_smooth D i (D.room i) t ht).of_le
      (by exact_mod_cast ha)).contDiffAt ((D.room_open i).mem_nhds ht)
  have hsub := iteratedDeriv_sub hres hcorr
  have hresJet : iteratedDeriv a (D.residual i) t = residualCurveJet a (D.residual i) t := by
    rw [iteratedDeriv_eq_iterate]
    rfl
  have hcorrJet : iteratedDeriv a (seamCorrection D i) t = seamCorrectionJet D i a t := by
    rw [iteratedDeriv_eq_iterate]
    exact seamCorrection_jet D i a t
  change residualCurveJet a (D.residual i - seamCorrection D i) t = _
  calc
    residualCurveJet a (D.residual i - seamCorrection D i) t =
        iteratedDeriv a (D.residual i - seamCorrection D i) t := by
          rw [residualCurveJet, ← iteratedDeriv_eq_iterate]
    _ = iteratedDeriv a (D.residual i) t - iteratedDeriv a (seamCorrection D i) t := hsub
    _ = residualCurveJet a (D.residual i) t - seamCorrectionJet D i a t := by
          rw [hresJet, hcorrJet]

theorem adjustedResidualJet_succ (D : PiecewiseTaylorData q seams N)
    (i : Fin seams) (a : ℕ) (ha : a < N) :
    residualCurveJet a (adjustedResidual D i.succ) (D.cut (i.val + 1)) =
      residualCurveJet a (adjustedResidual D i.castSucc) (D.cut (i.val + 1)) := by
  have hleft : D.cut (i.val + 1) ∈ D.room i.succ := by
    apply D.interval_room i.succ
    constructor
    · simp [Fin.val_succ]
    · exact (D.ordered (i.val + 1) (by omega)).le
  have hright : D.cut (i.val + 1) ∈ D.room i.castSucc := by
    apply D.interval_room i.castSucc
    constructor
    · exact (D.ordered i.val (by omega)).le
    · simp [Fin.val_castSucc]
  rw [adjustedResidual_jet D i.succ a (by omega) hleft,
    adjustedResidual_jet D i.castSucc a (by omega) hright,
    seamCorrectionJet_succ D i a ha]
  simp [PiecewiseTaylorData.jump]
  abel

theorem cut_nonnegative (D : PiecewiseTaylorData q seams N)
    (n : ℕ) (hn : n ≤ seams) : 0 ≤ D.cut n := by
  induction n with
  | zero => simp [D.starts_zero]
  | succ n ih =>
    have hn' : n ≤ seams := by omega
    exact (ih hn').trans (D.ordered n hn').le

theorem seamCorrectionJet_nth_zero (D : PiecewiseTaylorData q seams N)
    (i : Fin (seams + 1)) (t : ℝ) : seamCorrectionJet D i N t = 0 := by
  unfold seamCorrectionJet
  apply Finset.sum_eq_zero
  intro j hj
  exact seamPolynomial_nth_deriv_zero D (seamIndex i j) t

theorem adjustedResidual_nth_jet (D : PiecewiseTaylorData q seams N)
    (i : Fin (seams + 1)) {t : ℝ} (ht : t ∈ D.room i) :
    residualCurveJet N (adjustedResidual D i) t =
      residualCurveJet N (D.residual i) t := by
  rw [adjustedResidual_jet D i N le_rfl ht, seamCorrectionJet_nth_zero, sub_zero]

theorem adjustedResidual_interval_bound (D : PiecewiseTaylorData q seams N)
    (i : Fin (seams + 1)) (a : ℕ) (ha : a < N) {t : ℝ}
    (ht : t ∈ Icc (D.cut i.val) (D.cut (i.val + 1)))
    (leftBound : ∀ b, b < N →
      ‖residualCurveJet b (adjustedResidual D i) (D.cut i.val)‖ ≤
        D.constant * D.cut i.val ^ (N - b) / ((N - b).factorial : ℝ)) :
    ‖residualCurveJet a (adjustedResidual D i) t‖ ≤
      D.constant * t ^ (N - a) / ((N - a).factorial : ℝ) := by
  let c := D.cut i.val
  let m := N - a
  let k := m - 1
  let δ := t - c
  have hm : 0 < m := by dsimp [m]; omega
  have hc : 0 ≤ c := by
    dsimp [c]
    exact cut_nonnegative D i.val (by omega)
  have hctle : c ≤ t := ht.1
  by_cases hct : c = t
  · subst t
    simpa [c, m, adjustedResidual] using leftBound a ha
  · have hctlt : c < t := lt_of_le_of_ne hctle hct
    have hk : k + 1 = m := by
      dsimp [k]
      exact Nat.sub_add_cancel (Nat.one_le_of_lt hm)
    let f : ℝ → ComplexSpace q := deriv^[a] (adjustedResidual D i)
    let T := taylorWithinEval f k (Icc c t) c t
    have hseg : Icc c t ⊆ D.room i := by
      have hsmall : Icc c t ⊆ Icc c (D.cut (i.val + 1)) := by
        intro x hx
        exact ⟨hx.1, hx.2.trans ht.2⟩
      exact hsmall.trans (by simpa [c] using D.interval_room i)
    have hf : ContDiffOn ℝ m f (Icc c t) := by
      intro x hx
      have hxroom := hseg hx
      have hA : ContDiffAt ℝ N (adjustedResidual D i) x :=
        (adjustedResidual_smooth D i x hxroom).contDiffAt
          ((D.room_open i).mem_nhds hxroom)
      have hfx := contDiffAt_derivIterate hA (Nat.le_of_lt ha)
      have hfx' : ContDiffAt ℝ m f x := by simpa [f, m] using hfx
      exact hfx'.contDiffWithinAt
    have hderiv : ∀ x ∈ Icc c t,
        ‖iteratedDerivWithin m f (Icc c t) x‖ ≤ D.constant := by
      intro x hx
      have hxroom := hseg hx
      have hA : ContDiffAt ℝ N (adjustedResidual D i) x :=
        (adjustedResidual_smooth D i x hxroom).contDiffAt
          ((D.room_open i).mem_nhds hxroom)
      have hfx : ContDiffAt ℝ m f x := by
        simpa [f, m] using contDiffAt_derivIterate hA (Nat.le_of_lt ha)
      have hwithin := iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc hctlt) hfx hx
      have hglobal : iteratedDeriv m f x = residualCurveJet N (adjustedResidual D i) x := by
        change iteratedDeriv m (deriv^[a] (adjustedResidual D i)) x =
          deriv^[N] (adjustedResidual D i) x
        rw [iteratedDeriv_eq_iterate, derivIterate_add]
        rw [show a + m = N by dsimp [m]; omega]
      have htop := adjustedResidual_nth_jet D i hxroom
      have hxpiece : x ∈ Icc (D.cut i.val) (D.cut (i.val + 1)) := by
        exact ⟨hx.1, hx.2.trans ht.2⟩
      rw [hwithin, hglobal, htop]
      exact D.highest_bound i x hxpiece
    have hkm : (k : ℕ∞ω) + 1 = (m : ℕ∞ω) := by
      have hkcast : ((k + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) := congrArg Nat.cast hk
      simpa only [Nat.cast_add, Nat.cast_one] using hkcast
    have hf' : ContDiffOn ℝ (k + 1) f (Icc c t) := by
      rw [hkm]
      exact hf
    have hderiv' : ∀ x ∈ Icc c t,
        ‖iteratedDerivWithin (k + 1) f (Icc c t) x‖ ≤ D.constant := by
      intro x hx
      rw [hk]
      exact hderiv x hx
    have hrem₀ := taylor_integral_remainder_norm_bound
      (k := k) (f := f) (a := c) (b := t) (C := D.constant) hctle hf' hderiv'
    have hcI : c ∈ Icc c t := ⟨le_rfl, hctle⟩
    have hAat : ContDiffAt ℝ N (adjustedResidual D i) c := by
      have hcroom := hseg hcI
      exact (adjustedResidual_smooth D i c hcroom).contDiffAt
        ((D.room_open i).mem_nhds hcroom)
    have hfat : ContDiffAt ℝ m f c := by
      simpa [f, m] using contDiffAt_derivIterate hAat (by omega)
    have hTaylorEq : T =
        ∑ r ∈ Finset.range (k + 1),
          (((r.factorial : ℝ)⁻¹ * δ ^ r) •
            residualCurveJet (a + r) (adjustedResidual D i) c) := by
      dsimp [T]
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro r hr
      have hrle : r ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hrm : r ≤ m := by omega
      have hfr : ContDiffAt ℝ r f c := hfat.of_le (by exact_mod_cast hrm)
      have hjet := iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc hctlt) hfr hcI
      have hjet' : deriv^[r] (deriv^[a] (adjustedResidual D i)) c =
          residualCurveJet (a + r) (adjustedResidual D i) c := by
        change deriv^[r] (deriv^[a] (adjustedResidual D i)) c =
          deriv^[a + r] (adjustedResidual D i) c
        rw [derivIterate_add]
      rw [hjet, iteratedDeriv_eq_iterate]
      rw [hjet']
    have hterm : ∀ r, r < m →
        ‖(((r.factorial : ℝ)⁻¹ * δ ^ r) •
            residualCurveJet (a + r) (adjustedResidual D i) c)‖ ≤
          D.constant * c ^ (m - r) * δ ^ r /
            ((r.factorial : ℝ) * ((m - r).factorial : ℝ)) := by
      intro r hr
      have har : a + r < N := by dsimp [m] at hr; omega
      have hidx : N - (a + r) = m - r := by dsimp [m]; omega
      have hleft := leftBound (a + r) har
      rw [hidx] at hleft
      have hcoeff : 0 ≤ (r.factorial : ℝ)⁻¹ * δ ^ r :=
        mul_nonneg (inv_nonneg.mpr (by positivity)) (pow_nonneg (sub_nonneg.mpr hctle) _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
      calc
        ((r.factorial : ℝ)⁻¹ * δ ^ r) *
            ‖residualCurveJet (a + r) (adjustedResidual D i) c‖ ≤
          ((r.factorial : ℝ)⁻¹ * δ ^ r) *
            (D.constant * c ^ (m - r) / ((m - r).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hleft hcoeff
        _ = D.constant * c ^ (m - r) * δ ^ r /
            ((r.factorial : ℝ) * ((m - r).factorial : ℝ)) := by
              have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
              have hfac' : ((m - r).factorial : ℝ) ≠ 0 := by positivity
              field_simp [hfac, hfac']
    have hTnorm : ‖T‖ ≤
        ∑ r ∈ Finset.range m,
          D.constant * c ^ (m - r) * δ ^ r /
            ((r.factorial : ℝ) * ((m - r).factorial : ℝ)) := by
      rw [hTaylorEq, hk]
      calc
        ‖∑ r ∈ Finset.range m,
            (((r.factorial : ℝ)⁻¹ * δ ^ r) •
              residualCurveJet (a + r) (adjustedResidual D i) c)‖ ≤
          ∑ r ∈ Finset.range m,
            ‖((r.factorial : ℝ)⁻¹ * δ ^ r) •
              residualCurveJet (a + r) (adjustedResidual D i) c‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range m,
            D.constant * c ^ (m - r) * δ ^ r /
              ((r.factorial : ℝ) * ((m - r).factorial : ℝ)) :=
          Finset.sum_le_sum fun r hr => hterm r (Finset.mem_range.mp hr)
    have hrem : ‖f t - T‖ ≤
        D.constant * δ ^ m / (m.factorial : ℝ) := by
      dsimp [T, δ, f, m] at hrem₀ ⊢
      simpa [hk] using hrem₀
    have hbinom := factorial_binomial_sum m D.constant c δ
    have hcδ : c + δ = t := by dsimp [δ]; exact add_sub_cancel _ _
    rw [hcδ] at hbinom
    have hvalue : ‖f t‖ ≤ D.constant * t ^ m / (m.factorial : ℝ) := by
      calc
        ‖f t‖ = ‖(f t - T) + T‖ := by rw [sub_add_cancel]
        _ ≤ ‖f t - T‖ + ‖T‖ := norm_add_le _ _
        _ ≤ D.constant * δ ^ m / (m.factorial : ℝ) +
            ∑ r ∈ Finset.range m,
              D.constant * c ^ (m - r) * δ ^ r /
                ((r.factorial : ℝ) * ((m - r).factorial : ℝ)) := add_le_add hrem hTnorm
        _ = D.constant * t ^ m / (m.factorial : ℝ) := by
          rw [add_comm]
          exact hbinom
    simpa [f, m, residualCurveJet] using hvalue

theorem adjustedResidual_all_interval_bound (D : PiecewiseTaylorData q seams N) :
    ∀ n (hn : n ≤ seams), ∀ a, a < N → ∀ t,
      t ∈ Icc (D.cut n) (D.cut (n + 1)) →
      ‖residualCurveJet a
        (adjustedResidual D (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (seams + 1))) t‖ ≤
        D.constant * t ^ (N - a) / ((N - a).factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro hn a ha t ht
    let i : Fin (seams + 1) := ⟨0, by omega⟩
    have hleft : ∀ b, b < N →
        ‖residualCurveJet b (adjustedResidual D i) (D.cut i.val)‖ ≤
          D.constant * D.cut i.val ^ (N - b) / ((N - b).factorial : ℝ) := by
      intro b hb
      have hroom : D.cut i.val ∈ D.room i := by
        apply D.interval_room i
        constructor
        · simp [i]
        · simpa [i] using (D.ordered 0 (by omega)).le
      have hcorr : seamCorrectionJet D i b (D.cut i.val) = 0 := by
        simp [seamCorrectionJet, i]
      have hinit := D.initial_zero b hb
      have hvalue : residualCurveJet b (adjustedResidual D i) (D.cut i.val) = 0 := by
        rw [adjustedResidual_jet D i b (by omega) hroom, hcorr]
        simpa [i, D.starts_zero] using hinit
      rw [hvalue]
      simp only [i, D.starts_zero]
      simp only [norm_zero]
      apply div_nonneg
      · exact mul_nonneg D.constant_nonnegative (pow_nonneg (by norm_num) _)
      · positivity
    have hti : t ∈ Icc (D.cut i.val) (D.cut (i.val + 1)) := by
      simpa [i] using ht
    have hbound := adjustedResidual_interval_bound D i a ha hti hleft
    simpa [i] using hbound
  | succ n ih =>
    intro hn a ha t ht
    have hnprev : n ≤ seams := by omega
    let j : Fin seams := ⟨n, by omega⟩
    let i : Fin (seams + 1) := j.succ
    have hleft : ∀ b, b < N →
        ‖residualCurveJet b (adjustedResidual D i) (D.cut (n + 1))‖ ≤
          D.constant * D.cut (n + 1) ^ (N - b) / ((N - b).factorial : ℝ) := by
      intro b hb
      have hprevHt : D.cut (n + 1) ∈ Icc (D.cut n) (D.cut (n + 1)) :=
        ⟨(D.ordered n hnprev).le, le_rfl⟩
      have hprev := ih hnprev b hb (D.cut (n + 1)) hprevHt
      have hseam := adjustedResidualJet_succ D j b hb
      have hseamNorm :
          ‖residualCurveJet b (adjustedResidual D i) (D.cut (n + 1))‖ =
            ‖residualCurveJet b (adjustedResidual D j.castSucc) (D.cut (n + 1))‖ := by
        simpa [i, j] using congrArg (fun z => ‖z‖) hseam
      rw [hseamNorm]
      simpa [j] using hprev
    have hti : t ∈ Icc (D.cut i.val) (D.cut (i.val + 1)) := by
      simpa [i, j] using ht
    have hbound := adjustedResidual_interval_bound D i a ha hti (by
      intro b hb
      simpa [i] using hleft b hb)
    simpa [i, j] using hbound

theorem sum_seam_prefix {α : Type u} [AddCommMonoid α]
    (i : Fin (seams + 1)) (f : Fin seams → α) :
    (∑ j : Fin i.val, f (seamIndex i j)) =
      ∑ j : Fin seams, if j.val < i.val then f j else 0 := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun j _ => seamIndex i j)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    apply Fin.ext
    simpa [seamIndex] using congrArg Fin.val heq
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hjlt⟩
    refine ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    rfl
  · intro j hj
    rfl

theorem seamPolynomial_norm_bound (D : PiecewiseTaylorData q seams N)
    (j : Fin seams) (t : ℝ) (hseam : D.cut (j.val + 1) ≤ t) :
    ‖seamPolynomial D j t‖ ≤
      ∑ a ∈ Finset.range N,
        ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) := by
  unfold seamPolynomial
  calc
    ‖∑ a ∈ Finset.range N,
        ((t - D.cut (j.val + 1)) ^ a / (a.factorial : ℝ)) • D.jump j a‖ ≤
      ∑ a ∈ Finset.range N,
        ‖((t - D.cut (j.val + 1)) ^ a / (a.factorial : ℝ)) • D.jump j a‖ := norm_sum_le _ _
    _ = ∑ a ∈ Finset.range N,
        ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hcoeff : 0 ≤ (t - D.cut (j.val + 1)) ^ a / (a.factorial : ℝ) := by
        apply div_nonneg
        · exact pow_nonneg (sub_nonneg.mpr hseam) _
        · positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff,
        abs_of_nonneg (sub_nonneg.mpr hseam)]
      ring

theorem seamCorrection_norm_bound (D : PiecewiseTaylorData q seams N)
    (i : Fin (seams + 1)) (t : ℝ)
    (hseam : ∀ j : Fin seams, j.val < i.val → D.cut (j.val + 1) ≤ t) :
    ‖seamCorrection D i t‖ ≤
      ∑ j : Fin seams, if j.val < i.val then
        ∑ a ∈ Finset.range N,
          ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) else 0 := by
  let g : Fin seams → ℝ := fun j =>
    ∑ a ∈ Finset.range N,
      ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ)
  change ‖∑ j : Fin i.val, seamPolynomial D (seamIndex i j) t‖ ≤ _
  calc
    ‖∑ j : Fin i.val, seamPolynomial D (seamIndex i j) t‖ ≤
        ∑ j : Fin i.val, ‖seamPolynomial D (seamIndex i j) t‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin i.val, g (seamIndex i j) := by
      apply Finset.sum_le_sum
      intro j hj
      apply seamPolynomial_norm_bound
      apply hseam
      exact j.isLt
    _ = ∑ j : Fin seams, if j.val < i.val then g j else 0 := sum_seam_prefix i g
    _ = ∑ j : Fin seams, if j.val < i.val then
          ∑ a ∈ Finset.range N,
            ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) else 0 := by
      simp [g]

theorem cut_mono (D : PiecewiseTaylorData q seams N) {n m : ℕ}
    (hnm : n ≤ m) (hm : m ≤ seams) : D.cut n ≤ D.cut m := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    exact le_rfl
  | succ m ih =>
    by_cases hnm' : n ≤ m
    · exact (ih hnm' (by omega)).trans (D.ordered m (by omega)).le
    · have hn : n = m + 1 := by omega
      subst n
      exact le_rfl

theorem piecewise_taylor_exact_bound (D : PiecewiseTaylorData q seams N)
    (i : Fin (seams + 1)) (t : ℝ)
    (ht : t ∈ Icc (D.cut i.val) (D.cut (i.val + 1))) :
    ‖D.residual i t‖ ≤ D.constant * t ^ N / (N.factorial : ℝ) +
      ∑ j : Fin seams, if j.val < i.val then
        ∑ a ∈ Finset.range N,
          ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) else 0 := by
  have hiSeams : i.val ≤ seams := Nat.le_of_lt_succ i.isLt
  have hcorrected₀ := adjustedResidual_all_interval_bound D i.val hiSeams 0
    D.order_positive t ht
  have hcorrected : ‖adjustedResidual D i t‖ ≤
      D.constant * t ^ N / (N.factorial : ℝ) := by
    simpa [residualCurveJet] using hcorrected₀
  have hcorrection := seamCorrection_norm_bound D i t (by
    intro j hj
    have hi : i.val ≤ seams := by omega
    have hj' : j.val + 1 ≤ i.val := by omega
    exact (cut_mono D hj' hi).trans ht.1)
  have heq : D.residual i t = adjustedResidual D i t + seamCorrection D i t := by
    simp [adjustedResidual]
  calc
    ‖D.residual i t‖ = ‖adjustedResidual D i t + seamCorrection D i t‖ := by rw [heq]
    _ ≤ ‖adjustedResidual D i t‖ + ‖seamCorrection D i t‖ := norm_add_le _ _
    _ ≤ D.constant * t ^ N / (N.factorial : ℝ) +
        ∑ j : Fin seams, if j.val < i.val then
          ∑ a ∈ Finset.range N,
            ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) else 0 :=
          add_le_add hcorrected hcorrection

theorem jump_taylor_term_power_bound (D : PiecewiseTaylorData q seams N)
    {ε t : ℝ} (hε : 0 ≤ ε) (j : Fin seams) (a : ℕ) (ha : a < N)
    (hjump : ‖D.jump j a‖ ≤ ε * D.cut (j.val + 1) ^ (N - a))
    (hs : 0 ≤ D.cut (j.val + 1)) (hst : D.cut (j.val + 1) ≤ t) :
    ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) ≤ ε * t ^ N := by
  let s := D.cut (j.val + 1)
  let δ := |t - s|
  have ht : 0 ≤ t := hs.trans hst
  have hδ : δ ≤ t := by
    dsimp [δ, s]
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    linarith
  have hspow : s ^ (N - a) ≤ t ^ (N - a) := by
    dsimp [s]
    gcongr
  have hδpow : δ ^ a ≤ t ^ a := by gcongr
  have hfac : 1 ≤ (a.factorial : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero a))
  calc
    ‖D.jump j a‖ * δ ^ a / (a.factorial : ℝ) ≤
        (ε * s ^ (N - a)) * δ ^ a / (a.factorial : ℝ) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hjump (pow_nonneg (abs_nonneg _) _)) (by positivity)
    _ ≤ ε * s ^ (N - a) * δ ^ a := by
          have hnum : 0 ≤ (ε * s ^ (N - a)) * δ ^ a := by positivity
          apply (div_le_iff₀ (by positivity)).2
          nlinarith [mul_nonneg hnum (sub_nonneg.mpr hfac)]
    _ ≤ ε * t ^ (N - a) * t ^ a := by
          gcongr
    _ = ε * t ^ N := by
          calc
            ε * t ^ (N - a) * t ^ a = ε * (t ^ (N - a) * t ^ a) := by ring
            _ = ε * t ^ ((N - a) + a) := by rw [pow_add]
            _ = ε * t ^ N := by rw [Nat.sub_add_cancel (Nat.le_of_lt ha)]

theorem piecewise_jump_sum_power_bound (D : PiecewiseTaylorData q seams N)
    (i : Fin (seams + 1)) (t ε : ℝ)
    (ht : t ∈ Icc (D.cut i.val) (D.cut (i.val + 1))) (hε : 0 ≤ ε)
    (hjump : ∀ j a, a < N →
      ‖D.jump j a‖ ≤ ε * D.cut (j.val + 1) ^ (N - a)) :
    (∑ j : Fin seams, if j.val < i.val then
      ∑ a ∈ Finset.range N,
        ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) else 0) ≤
      (seams * N : ℕ) * ε * t ^ N := by
  have ht0 : 0 ≤ t := (cut_nonnegative D i.val (by omega)).trans ht.1
  have htermCount : 0 ≤ (N : ℝ) * ε * t ^ N := by positivity
  have hinner (j : Fin seams) :
      (if j.val < i.val then
        ∑ a ∈ Finset.range N,
          ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) else 0) ≤
        (N : ℝ) * ε * t ^ N := by
    by_cases hj : j.val < i.val
    · simp [hj]
      have hseam : D.cut (j.val + 1) ≤ t := by
        have hi : i.val ≤ seams := Nat.le_of_lt_succ i.isLt
        have hjle : j.val + 1 ≤ i.val := by omega
        exact (cut_mono D hjle hi).trans ht.1
      have hseam0 : 0 ≤ D.cut (j.val + 1) :=
        cut_nonnegative D (j.val + 1) (by omega)
      calc
        (∑ a ∈ Finset.range N,
          ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ)) ≤
          ∑ a ∈ Finset.range N, ε * t ^ N := by
            apply Finset.sum_le_sum
            intro a ha
            exact jump_taylor_term_power_bound D hε j a (Finset.mem_range.mp ha)
              (hjump j a (Finset.mem_range.mp ha)) hseam0 hseam
        _ = (N : ℝ) * ε * t ^ N := by simp; ring
    · simp [hj]
      exact htermCount
  calc
    (∑ j : Fin seams, if j.val < i.val then
        ∑ a ∈ Finset.range N,
          ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) else 0) ≤
      ∑ j : Fin seams, (N : ℝ) * ε * t ^ N :=
        Finset.sum_le_sum fun j hj => hinner j
    _ = (seams : ℝ) * (N : ℝ) * ε * t ^ N := by simp; ring
    _ = (seams * N : ℕ) * ε * t ^ N := by
      push_cast
      ring

end Hilbert16.DifferentialClearing

namespace Hilbert16.Blueprint.Packages

open Hilbert16.DifferentialClearing

theorem piecewise_taylor_residual_proof {q seams N : ℕ}
    (D : PiecewiseTaylorData q seams N) : PiecewiseTaylorBounds D := by
  refine ⟨piecewise_taylor_exact_bound D, ?_⟩
  intro ε hε hjump i t ht
  have hsum := piecewise_jump_sum_power_bound D i t ε ht hε hjump
  calc
    ‖D.residual i t‖ ≤ D.constant * t ^ N / (N.factorial : ℝ) +
        ∑ j : Fin seams, if j.val < i.val then
          ∑ a ∈ Finset.range N,
            ‖D.jump j a‖ * |t - D.cut (j.val + 1)| ^ a / (a.factorial : ℝ) else 0 :=
      piecewise_taylor_exact_bound D i t ht
    _ ≤ D.constant * t ^ N / (N.factorial : ℝ) +
        (seams * N : ℕ) * ε * t ^ N := add_le_add_right hsum _
    _ = (D.constant / (N.factorial : ℝ) + (seams * N : ℕ) * ε) * t ^ N := by
      push_cast
      ring

#print axioms piecewise_taylor_residual_proof

end Hilbert16.Blueprint.Packages

