import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.BoundedTaylorField
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.EliminationBounds

open Set Filter
open scoped ContDiff Topology

open Hilbert16.Blueprint
open Elimination


def coordinateVector {n : ℕ} (i : Fin n) : Space n :=
  Pi.single (M := fun _ : Fin n => ℝ) i 1

def ambientDirections {n : ℕ} : (word : List (Fin n)) → Fin word.length → Space n
  | [] => Fin.elim0
  | i :: rest => Fin.cons (coordinateVector i) (ambientDirections rest)

theorem ambientDirections_replicate {n : ℕ} (slot : Fin n) (j : ℕ) :
    ambientDirections (List.replicate j slot) = fun _ => coordinateVector slot := by
  induction j with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ j ih =>
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [ambientDirections, List.replicate_succ, coordinateVector]
      · simpa [ambientDirections, List.replicate_succ] using congrFun ih i

def reverseTaylor1D (f : ℝ → ℝ) (J : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, (-w) ^ j / (Nat.factorial j : ℝ) * iteratedDeriv j f w

def reverseCoefficient {n : ℕ} (slot : Fin n) (j : ℕ) (x : Space n) : ℝ :=
  (-x slot) ^ j / (Nat.factorial j : ℝ)

def negCoordinate {n : ℕ} (slot : Fin n) : Space n →L[ℝ] ℝ :=
  -ContinuousLinearMap.proj slot

def coefficientOuter (p : ℕ) (z : ℝ) : ℝ :=
  (Nat.factorial p : ℝ)⁻¹ * z ^ p

def transverseLine {n : ℕ} (slot : Fin n) (u : Space n) (f : Space n → ℝ) : ℝ → ℝ :=
  fun z => f (Function.update u slot z)

theorem negCoordinate_apply {n : ℕ} (slot : Fin n) (x : Space n) :
    negCoordinate slot x = -x slot := by
  simp [negCoordinate]

theorem negCoordinate_norm_le_one {n : ℕ} (slot : Fin n) : ‖negCoordinate slot‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [negCoordinate_apply, norm_neg]
  simpa using norm_le_pi_norm x slot

theorem coefficientOuter_iteratedFDeriv_bound {p m : ℕ} {z : ℝ}
    (hm : m ≤ p) (hz : |z| ≤ 1) :
    ‖iteratedFDeriv ℝ m (coefficientOuter p) z‖ ≤
      ((p + 1 : ℝ) ^ m) * |z| ^ (p - m) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hderiv : iteratedDeriv m (coefficientOuter p) z =
      (Nat.factorial p : ℝ)⁻¹ * (p.descFactorial m : ℝ) * z ^ (p - m) := by
    change iteratedDeriv m (fun y : ℝ => (Nat.factorial p : ℝ)⁻¹ * y ^ p) z = _
    calc
      iteratedDeriv m (fun y : ℝ => (Nat.factorial p : ℝ)⁻¹ * y ^ p) z =
          (Nat.factorial p : ℝ)⁻¹ * iteratedDeriv m (fun y : ℝ => y ^ p) z := by
            exact iteratedDeriv_const_mul (Nat.factorial p : ℝ)⁻¹ (by fun_prop)
      _ = (Nat.factorial p : ℝ)⁻¹ * (p.descFactorial m : ℝ) * z ^ (p - m) := by
        rw [iteratedDeriv_pow]
        ring
  rw [hderiv, Real.norm_eq_abs, abs_mul, abs_mul]
  have hfact : 1 ≤ (Nat.factorial p : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos p)
  have hfactor : (Nat.factorial p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hfact
  have hdesc : (p.descFactorial m : ℝ) ≤ ((p + 1 : ℝ) ^ m) := by
    have hnat := Nat.descFactorial_le_pow p m
    calc
      (p.descFactorial m : ℝ) ≤ (p ^ m : ℝ) := by exact_mod_cast hnat
      _ ≤ ((p + 1 : ℝ) ^ m) := by gcongr <;> norm_num
  have hdescAbs : |(p.descFactorial m : ℝ)| ≤ ((p + 1 : ℝ) ^ m) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hdesc
  have hpow : |z| ^ (p - m) ≤ 1 := by
    exact pow_le_one₀ (abs_nonneg z) hz
  calc
    |(Nat.factorial p : ℝ)⁻¹| * |(p.descFactorial m : ℝ)| * |z ^ (p - m)| ≤
        1 * ((p + 1 : ℝ) ^ m) * |z| ^ (p - m) := by
      rw [abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ (Nat.factorial p : ℝ))), abs_pow]
      gcongr
    _ = (p + 1 : ℝ) ^ m * |z| ^ (p - m) := by ring

theorem reverseCoefficient_iteratedFDeriv_bound {n : ℕ} (slot : Fin n)
    {p m : ℕ} (hm : m ≤ p) (x : Space n) (hw : |x slot| ≤ 1) :
    ‖iteratedFDeriv ℝ m (reverseCoefficient slot p) x‖ ≤
      (Nat.factorial m : ℝ) * ((p + 1 : ℝ) ^ m) * |x slot| ^ (p - m) := by
  have hOuter : ContDiff ℝ ∞ (coefficientOuter p) := by fun_prop [coefficientOuter]
  have hfun : reverseCoefficient slot p = fun y => coefficientOuter p (negCoordinate slot y) := by
    funext y
    simp [reverseCoefficient, coefficientOuter, negCoordinate_apply, div_eq_mul_inv, mul_comm]
  rw [hfun]
  change ‖iteratedFDeriv ℝ m (coefficientOuter p ∘ negCoordinate slot) x‖ ≤ _
  rw [(negCoordinate slot).iteratedFDeriv_comp_right hOuter x (i := m) (by simp)]
  have hL := negCoordinate_norm_le_one slot
  have hprod : (∏ i : Fin m, ‖negCoordinate slot‖) ≤ 1 := by
    simp only [Finset.prod_const, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc
    ‖(iteratedFDeriv ℝ m (coefficientOuter p) (negCoordinate slot x)).compContinuousLinearMap
        (fun _ => negCoordinate slot)‖ ≤
      ‖iteratedFDeriv ℝ m (coefficientOuter p) (negCoordinate slot x)‖ *
        ∏ i : Fin m, ‖negCoordinate slot‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ m (coefficientOuter p) (negCoordinate slot x)‖ := by
      exact mul_le_of_le_one_right (norm_nonneg _) hprod
    _ ≤ (Nat.factorial m : ℝ) * ((p + 1 : ℝ) ^ m) * |x slot| ^ (p - m) := by
      calc
        ‖iteratedFDeriv ℝ m (coefficientOuter p) (negCoordinate slot x)‖ ≤
            ((p + 1 : ℝ) ^ m) * |x slot| ^ (p - m) := by
              simpa [negCoordinate_apply, abs_neg] using
                coefficientOuter_iteratedFDeriv_bound hm (z := negCoordinate slot x)
                  (by simpa [negCoordinate_apply, abs_neg] using hw)
        _ ≤ (Nat.factorial m : ℝ) * ((p + 1 : ℝ) ^ m) * |x slot| ^ (p - m) := by
              have hfac : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
              calc
                ((p + 1 : ℝ) ^ m) * |x slot| ^ (p - m) ≤
                    1 * (((p + 1 : ℝ) ^ m) * |x slot| ^ (p - m)) := by simp
                _ ≤ (Nat.factorial m : ℝ) *
                    (((p + 1 : ℝ) ^ m) * |x slot| ^ (p - m)) :=
                      mul_le_mul_of_nonneg_right hfac (by positivity)
                _ = (Nat.factorial m : ℝ) * ((p + 1 : ℝ) ^ m) * |x slot| ^ (p - m) := by ring

def boundaryDerivativeConstant (p m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * (Nat.factorial i : ℝ) * ((p + 1 : ℝ) ^ i)

def reverseTaylorErrorConstant (J : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => reverseTaylorErrorConstant J m + boundaryDerivativeConstant (J - 1) m

theorem boundaryDerivativeConstant_nonneg (p m : ℕ) : 0 ≤ boundaryDerivativeConstant p m := by
  unfold boundaryDerivativeConstant
  apply Finset.sum_nonneg
  intro i hi
  positivity

theorem reverseTaylorErrorConstant_nonneg (J m : ℕ) : 0 ≤ reverseTaylorErrorConstant J m := by
  induction m with
  | zero => simp [reverseTaylorErrorConstant]
  | succ m ih =>
      simp [reverseTaylorErrorConstant]
      exact add_nonneg ih (boundaryDerivativeConstant_nonneg (J - 1) m)

theorem ambientJet_contDiffOn {n : ℕ} {s : Set (Space n)} (hs : IsOpen s)
    (word : List (Fin n)) {f : Space n → ℝ} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (ambientJet word f) s := by
  induction word with
  | nil => simpa [ambientJet] using hf
  | cons i rest ih =>
      rw [ambientJet]
      have hderiv : ContDiffOn ℝ ∞ (fderiv ℝ (ambientJet rest f)) s :=
        ih.fderiv_of_isOpen hs (by simp)
      have hconst : ContDiffOn ℝ ∞
          (fun _ : Space n => Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) s :=
        by fun_prop
      simpa only [ambientJet, Function.comp_apply] using
        hderiv.clm_apply hconst

def reverseTaylorError {n : ℕ} (slot : Fin n) (J : ℕ)
    (f : Space n → ℝ) (x : Space n) : ℝ :=
  reverseTaylor slot J f x - f (transverseCenter slot x)

def tangentDerivative {n : ℕ} (slot : Fin n) (f : Space n → ℝ)
    (v : Space n) : Space n → ℝ :=
  fun x => fderiv ℝ f x (transverseCenter slot v)

theorem differentiableAt_transverseCenter {n : ℕ} (slot : Fin n) (x : Space n) :
    DifferentiableAt ℝ (transverseCenter slot) x := by
  have hfun : transverseCenter slot = fun y i => if i = slot then 0 else y i := by
    funext y i
    by_cases h : i = slot <;> simp [transverseCenter, h]
  rw [hfun, differentiableAt_pi]
  intro i
  by_cases h : i = slot
  · subst i
    simp
  · simp [h]
    fun_prop

theorem fderiv_transverseCenter_apply {n : ℕ} (slot : Fin n) (x v : Space n) :
    fderiv ℝ (transverseCenter slot) x v = transverseCenter slot v := by
  have hfun : transverseCenter slot = fun y i => if i = slot then 0 else y i := by
    funext y i
    by_cases h : i = slot <;> simp [transverseCenter, h]
  have hdiff : ∀ i, DifferentiableAt ℝ
      (fun y : Space n => if i = slot then 0 else y i) x := by
    intro i
    by_cases h : i = slot
    · subst i
      simp
    · simp [h]
      fun_prop
  rw [hfun, fderiv_pi hdiff]
  ext i
  by_cases h : i = slot
  · subst i
    simp
  · have hid : (fderiv ℝ (fun y : Space n => y i) x) v = v i := by
      simp [fderiv_apply]
    simpa [h, hid]

theorem fderiv_reverseCoefficient {n : ℕ} (slot : Fin n) (j : ℕ)
    (x v : Space n) :
    fderiv ℝ (reverseCoefficient slot j) x v =
      if j = 0 then 0 else -v slot * reverseCoefficient slot (j - 1) x := by
  let a : Space n → ℝ := fun y => -y slot
  have ha : DifferentiableAt ℝ a x := by
    dsimp [a]
    fun_prop
  have hslot : fderiv ℝ (fun y : Space n => y slot) x = ContinuousLinearMap.proj slot := by
    simp [fderiv_apply]
  have haderiv : fderiv ℝ a x v = -v slot := by
    change fderiv ℝ (fun y : Space n => -y slot) x v = -v slot
    rw [show (fun y : Space n => -y slot) = -(fun y => y slot) by rfl]
    rw [fderiv_neg, hslot]
    simp
  have hpow := fderiv_pow j ha
  by_cases hj : j = 0
  · subst j
    simp only [if_true]
    have hfun : reverseCoefficient slot 0 = fun _ : Space n => (1 : ℝ) := by
      funext y
      simp [reverseCoefficient]
    rw [hfun]
    simp
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    have hjfactNat : Nat.factorial j = j * Nat.factorial (j - 1) := by
      rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj), Nat.factorial_succ]
      rw [show (j - 1 + 1) - 1 = j - 1 by omega]
    have hjfact : (Nat.factorial j : ℝ) = j * (Nat.factorial (j - 1) : ℝ) := by
      exact_mod_cast hjfactNat
    have hpow' : fderiv ℝ (fun y => a y ^ j) x =
        (j • a x ^ (j - 1)) • fderiv ℝ a x := by
      change fderiv ℝ (fun y => a y ^ j) x = _
      exact hpow
    rw [show reverseCoefficient slot j = fun y =>
        (Nat.factorial j : ℝ)⁻¹ * a y ^ j by
          funext y
          simp [reverseCoefficient, a, div_eq_mul_inv, mul_comm]]
    rw [fderiv_const_mul (ha.fun_pow j), hpow']
    simp only [ContinuousLinearMap.smul_apply, haderiv, smul_eq_mul, if_neg hj]
    rw [hjfact]
    simp [reverseCoefficient, a]
    field_simp

theorem ambientJet_eq_iteratedFDeriv {n : ℕ} (word : List (Fin n))
    (f : Space n → ℝ) (x : Space n) (hf : ContDiff ℝ ∞ f) :
    ambientJet word f x =
      (iteratedFDeriv ℝ word.length f x) (ambientDirections word) := by
  induction word generalizing f x with
  | nil => simp [ambientJet, ambientDirections]
  | cons i rest ih =>
      have hfun : ambientJet rest f = fun y =>
          (iteratedFDeriv ℝ rest.length f y) (ambientDirections rest) := by
        funext y
        exact ih f y hf
      simp only [ambientJet, ambientDirections]
      rw [hfun]
      have hlt : (rest.length : ℕ∞ω) < ∞ := by
        exact_mod_cast (ENat.natCast_lt_top rest.length)
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ rest.length f) x :=
        (hf.differentiable_iteratedFDeriv hlt).differentiableAt
      rw [fderiv_continuousMultilinear_apply_const hdiff]
      simp [coordinateVector, iteratedFDeriv_succ_apply_left]

theorem ambientJet_norm_le_iteratedFDeriv {n : ℕ} (word : List (Fin n))
    (f : Space n → ℝ) (x : Space n) (hf : ContDiff ℝ ∞ f) :
    ‖ambientJet word f x‖ ≤ ‖iteratedFDeriv ℝ word.length f x‖ := by
  rw [ambientJet_eq_iteratedFDeriv word f x hf]
  have hdirs : ∀ i : Fin word.length, ‖ambientDirections word i‖ = 1 := by
    induction word with
    | nil => intro i; exact Fin.elim0 i
    | cons j rest ih =>
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [ambientDirections, coordinateVector, Pi.norm_single]
        · simpa [ambientDirections] using ih i
  calc
    ‖(iteratedFDeriv ℝ word.length f x) (ambientDirections word)‖ ≤
        ‖iteratedFDeriv ℝ word.length f x‖ *
          ∏ i, ‖ambientDirections word i‖ := by
            exact (iteratedFDeriv ℝ word.length f x).le_opNorm _
    _ = ‖iteratedFDeriv ℝ word.length f x‖ := by simp [hdirs]

theorem norm_transverseCenter_le {n : ℕ} (slot : Fin n) (v : Space n) :
    ‖transverseCenter slot v‖ ≤ ‖v‖ := by
  have hcoord : ∀ i : Fin n, ‖transverseCenter slot v i‖ ≤ ‖v‖ := by
    intro i
    by_cases hi : i = slot
    · subst i
      simp [transverseCenter]
    · simpa [transverseCenter, hi] using norm_le_pi_norm v i
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 hcoord

theorem reverseTaylorError_contDiff {n : ℕ} (slot : Fin n) (J : ℕ)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (reverseTaylorError slot J f) := by
  have hjet : ∀ j, ContDiff ℝ ∞ (ambientJet (List.replicate j slot) f) := by
    intro j
    exact contDiffOn_univ.mp
      (ambientJet_contDiffOn isOpen_univ (List.replicate j slot) hf.contDiffOn)
  have hcoeff : ∀ j, ContDiff ℝ ∞ (reverseCoefficient slot j) := by
    intro j
    fun_prop [reverseCoefficient]
  have hTaylor : ContDiff ℝ ∞ (reverseTaylor slot J f) := by
    unfold reverseTaylor
    apply ContDiff.sum
    intro j hj
    exact (hcoeff j).mul (hjet j)
  have hcenter : ContDiff ℝ ∞ (transverseCenter slot) := by
    have hfun : transverseCenter slot = fun y i => if i = slot then 0 else y i := by
      funext y i
      by_cases hi : i = slot <;> simp [transverseCenter, hi]
    rw [hfun, contDiff_pi]
    intro i
    by_cases hi : i = slot
    · subst i
      simp
      fun_prop
    · simp [transverseCenter, hi]
      fun_prop
  exact hTaylor.sub (hf.comp hcenter)

theorem tangentDerivative_contDiff {n : ℕ} (slot : Fin n) (f : Space n → ℝ)
    (v : Space n) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (tangentDerivative slot f v) := by
  have hderiv : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact hderiv.clm_apply (by fun_prop)

theorem tangentDerivative_iteratedFDeriv_norm_le {n : ℕ} (slot : Fin n)
    (f : Space n → ℝ) (v x : Space n) (m : ℕ) (hf : ContDiff ℝ ∞ f) :
    ‖iteratedFDeriv ℝ m (tangentDerivative slot f v) x‖ ≤
      ‖transverseCenter slot v‖ * ‖iteratedFDeriv ℝ (m + 1) f x‖ := by
  have hfd : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right (m := m) (by simp)
  have hbound := norm_iteratedFDeriv_clm_apply_const
    (f := fun y => fderiv ℝ f y) (c := transverseCenter slot v) (n := m)
    (hfd.contDiffAt (x := x)) (by simp)
  calc
    ‖iteratedFDeriv ℝ m (tangentDerivative slot f v) x‖ ≤
        ‖transverseCenter slot v‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ f) x‖ := by
          change ‖iteratedFDeriv ℝ m
            (fun y => (fderiv ℝ f y) (transverseCenter slot v)) x‖ ≤ _
          exact hbound
    _ = ‖transverseCenter slot v‖ * ‖iteratedFDeriv ℝ (m + 1) f x‖ := by
          rw [norm_iteratedFDeriv_fderiv]

theorem fderiv_ambientJet_apply {n : ℕ} (word : List (Fin n))
    (f : Space n → ℝ) (x v : Space n) (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (ambientJet word f) x v =
      (iteratedFDeriv ℝ (word.length + 1) f x)
        (Fin.cons v (ambientDirections word)) := by
  have hfun : ambientJet word f = fun y =>
      (iteratedFDeriv ℝ word.length f y) (ambientDirections word) := by
    funext y
    exact ambientJet_eq_iteratedFDeriv word f y hf
  have hlt : (word.length : ℕ∞ω) < ∞ := by
    exact_mod_cast (ENat.natCast_lt_top word.length)
  rw [hfun, fderiv_continuousMultilinear_apply_const
    ((hf.differentiable_iteratedFDeriv hlt) x)]
  simp [iteratedFDeriv_succ_apply_left]

theorem ambientJet_tangent_eq {n : ℕ} (slot : Fin n) (j : ℕ)
    (f : Space n → ℝ) (x v : Space n) (hf : ContDiff ℝ ∞ f) :
    ambientJet (List.replicate j slot) (tangentDerivative slot f v) x =
      (iteratedFDeriv ℝ ((List.replicate j slot).length + 1) f x)
        (Fin.snoc (ambientDirections (List.replicate j slot))
          (transverseCenter slot v)) := by
  have hfderiv : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have htangent : ContDiff ℝ ∞ (tangentDerivative slot f v) := by
    exact hfderiv.clm_apply (by fun_prop)
  rw [ambientJet_eq_iteratedFDeriv _ _ _ htangent]
  change (iteratedFDeriv ℝ (List.replicate j slot).length
      (fun y => (fderiv ℝ f y) (transverseCenter slot v)) x)
      (ambientDirections (List.replicate j slot)) = _
  rw [iteratedFDeriv_clm_apply_const_apply hfderiv (by simp)]
  simp [iteratedFDeriv_succ_apply_right]

theorem ambientJet_iteratedFDeriv_norm_le {n : ℕ} (word : List (Fin n))
    (m : ℕ) (f : Space n → ℝ) (x : Space n) (hf : ContDiff ℝ ∞ f) :
    ‖iteratedFDeriv ℝ m (ambientJet word f) x‖ ≤
      ‖iteratedFDeriv ℝ (m + word.length) f x‖ := by
  induction word generalizing m f with
  | nil => simp [ambientJet]
  | cons i rest ih =>
      have hrest : ContDiff ℝ ∞ (ambientJet rest f) := by
        exact contDiffOn_univ.mp
          (ambientJet_contDiffOn isOpen_univ rest hf.contDiffOn)
      have hfd : ContDiff ℝ m (fderiv ℝ (ambientJet rest f)) :=
        hrest.fderiv_right (m := m) (by simp)
      have hbound :
          ‖iteratedFDeriv ℝ m
            (fun y => (fderiv ℝ (ambientJet rest f) y) (coordinateVector i)) x‖ ≤
            ‖coordinateVector i‖ *
              ‖iteratedFDeriv ℝ m (fderiv ℝ (ambientJet rest f)) x‖ := by
        exact norm_iteratedFDeriv_clm_apply_const
          (f := fun y => fderiv ℝ (ambientJet rest f) y)
          (c := coordinateVector i) (n := m) (hfd.contDiffAt (x := x)) (by simp)
      calc
        ‖iteratedFDeriv ℝ m (ambientJet (i :: rest) f) x‖ ≤
            ‖coordinateVector i‖ *
              ‖iteratedFDeriv ℝ m (fderiv ℝ (ambientJet rest f)) x‖ := by
                simpa [ambientJet, coordinateVector, Pi.norm_single] using hbound
        _ = ‖iteratedFDeriv ℝ m (fderiv ℝ (ambientJet rest f)) x‖ := by
          simp [coordinateVector, Pi.norm_single]
        _ = ‖iteratedFDeriv ℝ (m + 1) (ambientJet rest f) x‖ := by
          rw [norm_iteratedFDeriv_fderiv]
        _ ≤ ‖iteratedFDeriv ℝ (m + 1 + rest.length) f x‖ := ih (m + 1) f hf
        _ = ‖iteratedFDeriv ℝ (m + (rest.length + 1)) f x‖ := by
          rw [show m + 1 + rest.length = m + (rest.length + 1) by omega]

theorem norm_reverseTaylorBoundary_le {n : ℕ} (slot : Fin n) (J m : ℕ)
    (hJ : 0 < J) (hm : m ≤ J - 1) (f : Space n → ℝ) (x : Space n) (hf : ContDiff ℝ ∞ f)
    (C : ℝ) (hC : 0 ≤ C)
    (hjets : ∀ r, r ≤ J + m → ∀ y, ‖iteratedFDeriv ℝ r f y‖ ≤ C)
    (hw : |x slot| ≤ 1) :
    ‖iteratedFDeriv ℝ m
        (fun y => reverseCoefficient slot (J - 1) y * ambientJet (List.replicate J slot) f y) x‖ ≤
      C * boundaryDerivativeConstant (J - 1) m * |x slot| ^ (J - 1 - m) := by
  have hJone : 1 ≤ J := Nat.succ_le_of_lt hJ
  have hJnat : J - 1 + 1 = J := Nat.sub_add_cancel hJone
  have hcast : ((J - 1 : ℕ) : ℝ) + 1 = (J : ℝ) := by exact_mod_cast hJnat
  have hcoeff : ContDiff ℝ ∞ (reverseCoefficient slot (J - 1)) := by
    fun_prop [reverseCoefficient]
  have hjet : ContDiff ℝ ∞ (ambientJet (List.replicate J slot) f) := by
    exact contDiffOn_univ.mp
      (ambientJet_contDiffOn isOpen_univ (List.replicate J slot) hf.contDiffOn)
  have hmul := norm_iteratedFDeriv_mul_le hcoeff hjet x (n := m) (by simp)
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (reverseCoefficient slot (J - 1)) x‖ *
        ‖iteratedFDeriv ℝ (m - i) (ambientJet (List.replicate J slot) f) x‖ ≤
      C * ((m.choose i : ℝ) * (Nat.factorial i : ℝ) * ((J : ℝ) ^ i)) *
        |x slot| ^ (J - 1 - m) := by
    intro i hi
    have hi' : i ≤ m := by simpa [Finset.mem_range] using hi
    have hip : i ≤ J - 1 := le_trans hi' hm
    have hcoeffBound := reverseCoefficient_iteratedFDeriv_bound slot hip x hw
    have hcoeffBound' :
        ‖iteratedFDeriv ℝ i (reverseCoefficient slot (J - 1)) x‖ ≤
          (Nat.factorial i : ℝ) * ((J : ℝ) ^ i) * |x slot| ^ ((J - 1) - i) := by
      calc
        ‖iteratedFDeriv ℝ i (reverseCoefficient slot (J - 1)) x‖ ≤
            (Nat.factorial i : ℝ) * (((J - 1 : ℕ) : ℝ) + 1) ^ i *
              |x slot| ^ ((J - 1) - i) := hcoeffBound
        _ = (Nat.factorial i : ℝ) * ((J : ℝ) ^ i) *
              |x slot| ^ ((J - 1) - i) := by rw [hcast]
    have hjetBound :
        ‖iteratedFDeriv ℝ (m - i) (ambientJet (List.replicate J slot) f) x‖ ≤ C := by
      calc
        ‖iteratedFDeriv ℝ (m - i) (ambientJet (List.replicate J slot) f) x‖ ≤
            ‖iteratedFDeriv ℝ ((m - i) + (List.replicate J slot).length) f x‖ :=
              ambientJet_iteratedFDeriv_norm_le (List.replicate J slot) (m - i) f x hf
        _ ≤ C := by
          apply hjets
          simp [List.length_replicate]
          omega
    have hpow : |x slot| ^ ((J - 1) - i) ≤ |x slot| ^ ((J - 1) - m) := by
      apply pow_le_pow_of_le_one (abs_nonneg _) hw
      omega
    have hchoose : 0 ≤ (m.choose i : ℝ) := by positivity
    have hbase : 0 ≤ (m.choose i : ℝ) *
        (Nat.factorial i : ℝ) * ((J : ℝ) ^ i) := by positivity
    calc
      (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (reverseCoefficient slot (J - 1)) x‖ *
          ‖iteratedFDeriv ℝ (m - i) (ambientJet (List.replicate J slot) f) x‖ ≤
        ((m.choose i : ℝ) *
          ((Nat.factorial i : ℝ) * ((J : ℝ) ^ i) * |x slot| ^ ((J - 1) - i))) *
          ‖iteratedFDeriv ℝ (m - i) (ambientJet (List.replicate J slot) f) x‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcoeffBound' hchoose) (norm_nonneg _)
      _ ≤ ((m.choose i : ℝ) *
          ((Nat.factorial i : ℝ) * ((J : ℝ) ^ i) * |x slot| ^ ((J - 1) - i))) * C :=
            mul_le_mul_of_nonneg_left hjetBound (by positivity)
      _ = C * ((m.choose i : ℝ) * (Nat.factorial i : ℝ) * ((J : ℝ) ^ i)) *
          |x slot| ^ ((J - 1) - i) := by ring
      _ ≤ C * ((m.choose i : ℝ) * (Nat.factorial i : ℝ) * ((J : ℝ) ^ i)) *
          |x slot| ^ (J - 1 - m) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
  calc
    ‖iteratedFDeriv ℝ m
        (fun y => reverseCoefficient slot (J - 1) y * ambientJet (List.replicate J slot) f y) x‖ ≤
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (reverseCoefficient slot (J - 1)) x‖ *
          ‖iteratedFDeriv ℝ (m - i) (ambientJet (List.replicate J slot) f) x‖ := hmul
    _ ≤ ∑ i ∈ Finset.range (m + 1),
        C * ((m.choose i : ℝ) * (Nat.factorial i : ℝ) * ((J : ℝ) ^ i)) *
          |x slot| ^ (J - 1 - m) := by
            apply Finset.sum_le_sum
            intro i hi
            exact hterm i hi
    _ = C * boundaryDerivativeConstant (J - 1) m * |x slot| ^ (J - 1 - m) := by
      calc
        _ = ∑ i ∈ Finset.range (m + 1),
            ((m.choose i : ℝ) * (Nat.factorial i : ℝ) * ((J : ℝ) ^ i)) *
              (C * |x slot| ^ (J - 1 - m)) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
        _ = (∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * (Nat.factorial i : ℝ) * ((J : ℝ) ^ i)) *
              (C * |x slot| ^ (J - 1 - m)) := by rw [Finset.sum_mul]
        _ = C * (∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * (Nat.factorial i : ℝ) * ((J : ℝ) ^ i)) *
              |x slot| ^ (J - 1 - m) := by ring
        _ = C * boundaryDerivativeConstant (J - 1) m * |x slot| ^ (J - 1 - m) := by
              simp [boundaryDerivativeConstant, hcast]

theorem deriv_ambientJet_transverseLine {n : ℕ} (slot : Fin n)
    (u : Space n) (word : List (Fin n)) (f : Space n → ℝ) (z : ℝ)
    (hf : ContDiff ℝ ∞ f) :
    deriv (fun t => ambientJet word f (Function.update u slot t)) z =
      ambientJet (slot :: word) f (Function.update u slot z) := by
  have hjet : ContDiff ℝ ∞ (ambientJet word f) := by
    exact contDiffOn_univ.mp (ambientJet_contDiffOn isOpen_univ word hf.contDiffOn)
  have houter : HasFDerivAt (ambientJet word f)
      (fderiv ℝ (ambientJet word f) (Function.update u slot z))
      (Function.update u slot z) :=
    ((hjet.contDiffAt (x := Function.update u slot z)).differentiableAt (by simp)).hasFDerivAt
  have hline := hasDerivAt_update u slot z
  have hcomp := houter.comp_hasDerivAt z hline
  change deriv (ambientJet word f ∘ Function.update u slot) z = _
  simpa [ambientJet, coordinateVector] using hcomp.deriv

theorem iteratedDeriv_transverseLine {n : ℕ} (slot : Fin n)
    (u : Space n) (j : ℕ) (f : Space n → ℝ) (z : ℝ)
    (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv j (transverseLine slot u f) z =
      ambientJet (List.replicate j slot) f (Function.update u slot z) := by
  induction j generalizing z with
  | zero => simp [transverseLine, ambientJet]
  | succ j ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv j (transverseLine slot u f) =
          fun t => ambientJet (List.replicate j slot) f (Function.update u slot t) := by
        funext t
        exact ih t
      rw [hfun]
      simpa [List.replicate_succ] using
        deriv_ambientJet_transverseLine slot u (List.replicate j slot) f z hf

theorem iteratedFDeriv_snoc_cons_eq {n : ℕ} (slot : Fin n) (j : ℕ)
    (f : Space n → ℝ) (x v : Space n) (hf : ContDiffAt ℝ ⊤ f x) :
    (iteratedFDeriv ℝ ((List.replicate j slot).length + 1) f x)
        (Fin.snoc (ambientDirections (List.replicate j slot)) v) =
      (iteratedFDeriv ℝ ((List.replicate j slot).length + 1) f x)
        (Fin.cons v (ambientDirections (List.replicate j slot))) := by
  let d := ambientDirections (List.replicate j slot)
  have hrev : Fin.cons v d ∘ Fin.revPerm = Fin.snoc d v := by
    change Fin.cons v (ambientDirections (List.replicate j slot)) ∘ Fin.revPerm =
      Fin.snoc (ambientDirections (List.replicate j slot)) v
    rw [ambientDirections_replicate slot j]
    change Fin.cons v (fun _ : Fin (List.replicate j slot).length => coordinateVector slot) ∘
        Fin.rev = Fin.snoc (fun _ => coordinateVector slot) v
    rw [Fin.cons_comp_rev]
    congr 1
  have hsym := hf.iteratedFDeriv_comp_perm (Fin.cons v d) Fin.revPerm
  rw [hrev] at hsym
  exact hsym

theorem ambientJet_adjacent_swap {n : ℕ} (i j : Fin n) (rest : List (Fin n))
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ambientJet (i :: j :: rest) f = ambientJet (j :: i :: rest) f := by
  have hrest : ContDiff ℝ ∞ (ambientJet rest f) :=
    contDiffOn_univ.mp (ambientJet_contDiffOn isOpen_univ rest hf.contDiffOn)
  funext x
  change fderiv ℝ (ambientJet (j :: rest) f) x (coordinateVector i) =
    fderiv ℝ (ambientJet (i :: rest) f) x (coordinateVector j)
  have hleft_fun : ambientJet (j :: rest) f =
      fun y => fderiv ℝ (ambientJet rest f) y (coordinateVector j) := rfl
  have hright_fun : ambientJet (i :: rest) f =
      fun y => fderiv ℝ (ambientJet rest f) y (coordinateVector i) := rfl
  rw [hleft_fun, hright_fun]
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ (ambientJet rest f)) x :=
    hrest.contDiffAt.fderiv_right (m := 1) (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (ambientJet rest f)) x :=
    hfd.differentiableAt (by norm_num)
  have hleft : fderiv ℝ (fun y => (fderiv ℝ (ambientJet rest f) y)
        (coordinateVector j)) x (coordinateVector i) =
      fderiv ℝ (fderiv ℝ (ambientJet rest f)) x (coordinateVector i) (coordinateVector j) := by
    have hconst : DifferentiableAt ℝ (fun _ : Space n => coordinateVector j) x := by fun_prop
    have h := fderiv_clm_apply hdiff hconst
    have h' := congrArg (fun L : Space n →L[ℝ] ℝ => L (coordinateVector i)) h
    simpa using h'
  have hright : fderiv ℝ (fun y => (fderiv ℝ (ambientJet rest f) y)
        (coordinateVector i)) x (coordinateVector j) =
      fderiv ℝ (fderiv ℝ (ambientJet rest f)) x (coordinateVector j) (coordinateVector i) := by
    have hconst : DifferentiableAt ℝ (fun _ : Space n => coordinateVector i) x := by fun_prop
    have h := fderiv_clm_apply hdiff hconst
    have h' := congrArg (fun L : Space n →L[ℝ] ℝ => L (coordinateVector j)) h
    simpa using h'
  rw [hleft, hright]
  exact (hrest.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem fderiv_ambientJet_split {n : ℕ} (slot : Fin n) (j : ℕ)
    (f : Space n → ℝ) (x v : Space n) (hf : ContDiff ℝ ∞ f)
    (hfAt : ContDiffAt ℝ ⊤ f x) :
    fderiv ℝ (ambientJet (List.replicate j slot) f) x v =
      ambientJet (List.replicate j slot) (tangentDerivative slot f v) x +
        v slot * ambientJet (List.replicate (j + 1) slot) f x := by
  let word := List.replicate j slot
  let d := ambientDirections word
  rw [fderiv_ambientJet_apply word f x v hf]
  have hsplit : v = transverseCenter slot v + v slot • coordinateVector slot := by
    ext i
    by_cases hi : i = slot <;> simp [transverseCenter, coordinateVector, hi]
  have hcons : Fin.cons (α := fun _ : Fin (word.length + 1) => Space n) v d =
      Fin.cons (α := fun _ : Fin (word.length + 1) => Space n)
        (transverseCenter slot v + v slot • coordinateVector slot) d :=
    by
      funext k
      cases k using Fin.cases with
      | zero => exact hsplit
      | succ k => rfl
  have hvertical :
      (iteratedFDeriv ℝ (word.length + 1) f x) (Fin.cons (coordinateVector slot) d) =
        ambientJet (List.replicate (j + 1) slot) f x := by
    rw [ambientJet_eq_iteratedFDeriv (List.replicate (j + 1) slot) f x hf]
    simp [word, d, List.replicate_succ, ambientDirections]
  calc
    (iteratedFDeriv ℝ (word.length + 1) f x)
        (Fin.cons (α := fun _ : Fin (word.length + 1) => Space n) v d) =
        (iteratedFDeriv ℝ (word.length + 1) f x)
            (Fin.cons (α := fun _ : Fin (word.length + 1) => Space n)
              (transverseCenter slot v + v slot • coordinateVector slot) d) := by
              exact congrArg (iteratedFDeriv ℝ (word.length + 1) f x) hcons
    _ = (iteratedFDeriv ℝ (word.length + 1) f x)
            (Fin.cons (α := fun _ : Fin (word.length + 1) => Space n)
              (transverseCenter slot v) d) +
          (iteratedFDeriv ℝ (word.length + 1) f x)
            (Fin.cons (α := fun _ : Fin (word.length + 1) => Space n)
              (v slot • coordinateVector slot) d) := by
              rw [ContinuousMultilinearMap.cons_add]
    _ = (iteratedFDeriv ℝ (word.length + 1) f x)
            (Fin.cons (α := fun _ : Fin (word.length + 1) => Space n)
              (transverseCenter slot v) d) +
          v slot * (iteratedFDeriv ℝ (word.length + 1) f x)
            (Fin.cons (α := fun _ : Fin (word.length + 1) => Space n)
              (coordinateVector slot) d) := by
              rw [ContinuousMultilinearMap.cons_smul]
              simp [smul_eq_mul]
    _ = ambientJet word (tangentDerivative slot f v) x +
          v slot * ambientJet (List.replicate (j + 1) slot) f x := by
              rw [← iteratedFDeriv_snoc_cons_eq slot j f x
                (transverseCenter slot v) hfAt,
                ambientJet_tangent_eq slot j f x v hf, hvertical]

theorem sum_range_succ_cancel {c F : ℕ → ℝ} (K : ℕ) :
    (∑ j ∈ Finset.range (K + 1), c j * F (j + 1)) -
        ∑ j ∈ Finset.range K, c j * F (j + 1) = c K * F (K + 1) := by
  rw [Finset.sum_range_succ]
  ring

theorem reverseCoefficient_derivative_sum {n : ℕ} (slot : Fin n) (J : ℕ)
    (hJ : 0 < J) (f : Space n → ℝ) (x v : Space n) :
    (∑ j ∈ Finset.range J, ambientJet (List.replicate j slot) f x *
        fderiv ℝ (reverseCoefficient slot j) x v) =
      -v slot * ∑ j ∈ Finset.range (J - 1),
        reverseCoefficient slot j x * ambientJet (List.replicate (j + 1) slot) f x := by
  have hJ' : J = (J - 1) + 1 := by omega
  rw [hJ']
  rw [Finset.sum_range_succ']
  have hzero : ambientJet (List.replicate 0 slot) f x *
      fderiv ℝ (reverseCoefficient slot 0) x v = 0 := by
    simp [fderiv_reverseCoefficient]
  rw [hzero, add_zero, show (J - 1 + 1) - 1 = J - 1 by omega]
  have hsucc : ∀ j, fderiv ℝ (reverseCoefficient slot (j + 1)) x v =
      -v slot * reverseCoefficient slot j x := by
    intro j
    rw [fderiv_reverseCoefficient]
    simp
  simp_rw [hsucc]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem fderiv_reverseTaylor_apply_sum {n : ℕ} (slot : Fin n) (J : ℕ)
    (f : Space n → ℝ) (x v : Space n) (hf : ContDiff ℝ ∞ f)
    (hfAt : ContDiffAt ℝ ⊤ f x) :
    fderiv ℝ (reverseTaylor slot J f) x v =
      (∑ j ∈ Finset.range J,
        reverseCoefficient slot j x *
          ambientJet (List.replicate j slot) (tangentDerivative slot f v) x) +
      v slot * (∑ j ∈ Finset.range J,
        reverseCoefficient slot j x * ambientJet (List.replicate (j + 1) slot) f x) +
      ∑ j ∈ Finset.range J,
        ambientJet (List.replicate j slot) f x * fderiv ℝ (reverseCoefficient slot j) x v := by
  have hjet : ∀ j, ContDiff ℝ ∞ (ambientJet (List.replicate j slot) f) := by
    intro j
    exact contDiffOn_univ.mp
      (ambientJet_contDiffOn isOpen_univ (List.replicate j slot) hf.contDiffOn)
  have hcoeff : ∀ j, ContDiff ℝ ∞ (reverseCoefficient slot j) := by
    intro j
    fun_prop [reverseCoefficient]
  have hterm_diff : ∀ j ∈ Finset.range J,
      DifferentiableAt ℝ (fun y => reverseCoefficient slot j y *
        ambientJet (List.replicate j slot) f y) x := by
    intro j hj
    have hc : DifferentiableAt ℝ (reverseCoefficient slot j) x :=
      ((hcoeff j).contDiffAt (x := x)).differentiableAt (by simp)
    have hd : DifferentiableAt ℝ (ambientJet (List.replicate j slot) f) x :=
      ((hjet j).contDiffAt (x := x)).differentiableAt (by simp)
    exact hc.mul hd
  have hderiv_sum : fderiv ℝ (reverseTaylor slot J f) x =
      ∑ j ∈ Finset.range J,
        fderiv ℝ (fun y => reverseCoefficient slot j y *
          ambientJet (List.replicate j slot) f y) x := by
    unfold reverseTaylor
    change fderiv ℝ (fun y => ∑ j ∈ Finset.range J,
      reverseCoefficient slot j y * ambientJet (List.replicate j slot) f y) x = _
    rw [fderiv_fun_sum hterm_diff]
  have hterm (j : ℕ) :
      (fderiv ℝ (fun y => reverseCoefficient slot j y *
        ambientJet (List.replicate j slot) f y) x) v =
        reverseCoefficient slot j x *
            ambientJet (List.replicate j slot) (tangentDerivative slot f v) x +
          v slot * (reverseCoefficient slot j x *
            ambientJet (List.replicate (j + 1) slot) f x) +
          ambientJet (List.replicate j slot) f x *
            fderiv ℝ (reverseCoefficient slot j) x v := by
    have hcoeffDiff := ((hcoeff j).contDiffAt (x := x)).differentiableAt (by simp)
    have hjetDiff := ((hjet j).contDiffAt (x := x)).differentiableAt (by simp)
    have hmul := fderiv_fun_mul hcoeffDiff hjetDiff
    have hmul_apply := congrArg (fun L : Space n →L[ℝ] ℝ => L v) hmul
    simp only [smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul] at hmul_apply
    rw [fderiv_ambientJet_split slot j f x v hf hfAt] at hmul_apply
    calc
      _ = reverseCoefficient slot j x *
          (ambientJet (List.replicate j slot) (tangentDerivative slot f v) x +
            v slot * ambientJet (List.replicate (j + 1) slot) f x) +
          ambientJet (List.replicate j slot) f x *
            fderiv ℝ (reverseCoefficient slot j) x v := hmul_apply
      _ = _ := by ring
  rw [hderiv_sum]
  rw [_root_.sum_apply]
  calc
    (∑ j ∈ Finset.range J,
        (fderiv ℝ (fun y => reverseCoefficient slot j y *
          ambientJet (List.replicate j slot) f y) x) v) =
      ∑ j ∈ Finset.range J,
        (reverseCoefficient slot j x *
            ambientJet (List.replicate j slot) (tangentDerivative slot f v) x +
          v slot * (reverseCoefficient slot j x *
            ambientJet (List.replicate (j + 1) slot) f x) +
          ambientJet (List.replicate j slot) f x *
            fderiv ℝ (reverseCoefficient slot j) x v) := by
              apply Finset.sum_congr rfl
              intro j hj
              exact hterm j
    _ = (∑ j ∈ Finset.range J,
          reverseCoefficient slot j x *
            ambientJet (List.replicate j slot) (tangentDerivative slot f v) x) +
        v slot * (∑ j ∈ Finset.range J,
          reverseCoefficient slot j x * ambientJet (List.replicate (j + 1) slot) f x) +
        ∑ j ∈ Finset.range J,
          ambientJet (List.replicate j slot) f x * fderiv ℝ (reverseCoefficient slot j) x v := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem reverseTaylorError_fderiv_apply {n : ℕ} (slot : Fin n) (J : ℕ)
    (hJ : 0 < J) (f : Space n → ℝ) (x v : Space n) (hf : ContDiff ℝ ∞ f)
    (hfAt : ContDiffAt ℝ ⊤ f x) :
    fderiv ℝ (reverseTaylorError slot J f) x v =
      reverseTaylorError slot J (tangentDerivative slot f v) x +
        v slot * reverseCoefficient slot (J - 1) x *
          ambientJet (List.replicate J slot) f x := by
  have hTaylorDiff : DifferentiableAt ℝ (reverseTaylor slot J f) x := by
    unfold reverseTaylor
    apply DifferentiableAt.fun_sum
    intro j hj
    have hcSmooth : ContDiff ℝ ∞ (reverseCoefficient slot j) := by
      fun_prop [reverseCoefficient]
    have hc : DifferentiableAt ℝ (reverseCoefficient slot j) x :=
      (hcSmooth.contDiffAt (x := x)).differentiableAt (by simp)
    have hd : DifferentiableAt ℝ (ambientJet (List.replicate j slot) f) x :=
      (contDiffOn_univ.mp
        (ambientJet_contDiffOn isOpen_univ (List.replicate j slot) hf.contDiffOn)).contDiffAt
        (x := x) |>.differentiableAt (by simp)
    exact hc.mul hd
  have hDiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hcenterDiff : DifferentiableAt ℝ (fun y => f (transverseCenter slot y)) x :=
    DifferentiableAt.fun_comp' (𝕜 := ℝ) (f := transverseCenter slot) (g := f) (x := x)
      (hDiff (transverseCenter slot x)) (differentiableAt_transverseCenter slot x)
  have hcenterApply :
      fderiv ℝ (fun y => f (transverseCenter slot y)) x v =
        tangentDerivative slot f v (transverseCenter slot x) := by
    have hcomp := (hDiff (transverseCenter slot x)).hasFDerivAt.comp x
      (differentiableAt_transverseCenter slot x).hasFDerivAt
    have hcomp' : fderiv ℝ (fun y => f (transverseCenter slot y)) x =
        (fderiv ℝ f (transverseCenter slot x)).comp
          (fderiv ℝ (transverseCenter slot) x) := hcomp.fderiv
    rw [hcomp']
    simp [fderiv_transverseCenter_apply, tangentDerivative]
  have hsub := fderiv_sub hTaylorDiff hcenterDiff
  have hsubApply := congrArg (fun L : Space n →L[ℝ] ℝ => L v) hsub
  have hTaylorSum := fderiv_reverseTaylor_apply_sum slot J f x v hf hfAt
  have hCoeffSum := reverseCoefficient_derivative_sum slot J hJ f x v
  let tangentSum := ∑ j ∈ Finset.range J,
    reverseCoefficient slot j x *
      ambientJet (List.replicate j slot) (tangentDerivative slot f v) x
  let widthSum := ∑ j ∈ Finset.range J,
    reverseCoefficient slot j x * ambientJet (List.replicate (j + 1) slot) f x
  let shortWidthSum := ∑ j ∈ Finset.range (J - 1),
    reverseCoefficient slot j x * ambientJet (List.replicate (j + 1) slot) f x
  have htel : widthSum - shortWidthSum =
      reverseCoefficient slot (J - 1) x * ambientJet (List.replicate J slot) f x := by
    dsimp [widthSum, shortWidthSum]
    have hK : J - 1 + 1 = J := by omega
    rw [← hK]
    simpa [show (J - 1) + 1 = J by omega] using
      (sum_range_succ_cancel
        (c := fun j => reverseCoefficient slot j x)
        (F := fun j => ambientJet (List.replicate j slot) f x) (J - 1))
  have hsubApply' : fderiv ℝ (reverseTaylorError slot J f) x v =
      (tangentSum + v slot * widthSum - v slot * shortWidthSum) -
        tangentDerivative slot f v (transverseCenter slot x) := by
    change fderiv ℝ (reverseTaylor slot J f -
      (fun y => f (transverseCenter slot y))) x v = _
    have hEval := hsubApply
    simp only [ContinuousLinearMap.sub_apply] at hEval
    rw [hTaylorSum, hCoeffSum, hcenterApply] at hEval
    simpa [reverseTaylorError, tangentSum, widthSum, shortWidthSum,
      sub_eq_add_neg, add_assoc] using hEval
  have htan : tangentSum - tangentDerivative slot f v (transverseCenter slot x) =
      reverseTaylorError slot J (tangentDerivative slot f v) x := by
    rfl
  calc
    fderiv ℝ (reverseTaylorError slot J f) x v =
        (tangentSum + v slot * widthSum - v slot * shortWidthSum) -
          tangentDerivative slot f v (transverseCenter slot x) := hsubApply'
    _ = reverseTaylorError slot J (tangentDerivative slot f v) x +
          v slot * reverseCoefficient slot (J - 1) x *
            ambientJet (List.replicate J slot) f x := by
          linear_combination (v slot) * htel + htan

theorem reverseTaylor1D_bound {f : ℝ → ℝ} {J : ℕ} (hJ : 0 < J)
    (hf : ContDiff ℝ ∞ f) (w C : ℝ)
    (hC : ∀ t, |iteratedDeriv J f t| ≤ C) :
    |reverseTaylor1D f J w - f 0| ≤ C * |w| ^ J / (Nat.factorial (J - 1) : ℝ) := by
  have hCn : 0 ≤ C := le_trans (abs_nonneg (iteratedDeriv J f 0)) (hC 0)
  let s := uIcc w 0
  have hw0 : w ≠ 0 ∨ w = 0 := ne_or_eq w 0
  rcases hw0 with hw0 | rfl
  · have hmem : w ∈ s := by simp [s]
    have hzero : (0 : ℝ) ∈ s := by simp [s]
    have hTaylor : taylorWithinEval f (J - 1) s w 0 = reverseTaylor1D f J w := by
      rw [taylor_within_apply]
      rw [show J - 1 + 1 = J by omega]
      unfold reverseTaylor1D
      apply Finset.sum_congr rfl
      intro j hj
      have hcont : ContDiffAt ℝ (j : ℕ∞) f w :=
        hf.contDiffAt.of_le (m := j) (by simp)
      have hderiv := iteratedDerivWithin_eq_iteratedDeriv (n := j)
        (uniqueDiffOn_uIcc hw0) hcont hmem
      rw [hderiv]
      simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hfseg : ContDiffOn ℝ (((J - 1) + 1 : ℕ) : ℕ∞) f s := by
      exact hf.contDiffOn.of_le (by simp)
    have hrem := taylor_integral_remainder (f := f) (x := 0) (x₀ := w)
      (n := J - 1) hfseg
    rw [hTaylor] at hrem
    rw [show J - 1 + 1 = J by omega] at hrem
    have hbound : ∀ t ∈ Set.Icc (min w 0) (max w 0),
        ‖((0 - t) ^ (J - 1) / (Nat.factorial (J - 1) : ℝ)) •
            iteratedDerivWithin J f s t‖ ≤
          (C / (Nat.factorial (J - 1) : ℝ)) * |w| ^ (J - 1) := by
      intro t ht
      have htS : t ∈ s := by simpa [s, uIcc] using ht
      have hcont : ContDiffAt ℝ (J : ℕ∞) f t :=
        hf.contDiffAt.of_le (m := J) (by simp)
      have hdt := iteratedDerivWithin_eq_iteratedDeriv (n := J)
        (uniqueDiffOn_uIcc hw0) hcont htS
      rw [hdt]
      have hdist : |0 - t| ≤ |w| := by
        have htw : t ∈ Set.uIcc w 0 := by simpa [uIcc, min_comm, max_comm] using ht
        rcases le_total w 0 with hle | hge
        · rw [uIcc_of_le hle] at htw
          rcases htw with ⟨htw₁, htw₂⟩
          rw [abs_of_nonneg (sub_nonneg.mpr htw₂), abs_of_nonpos hle]
          linarith
        · rw [uIcc_of_ge hge] at htw
          rcases htw with ⟨htw₁, htw₂⟩
          rw [abs_of_nonpos (sub_nonpos.mpr htw₁), abs_of_nonneg hge]
          linarith
      have hpow : |0 - t| ^ (J - 1) ≤ |w| ^ (J - 1) := by
        exact pow_le_pow_left₀ (abs_nonneg _) hdist _
      have hderiv_bound : |iteratedDeriv J f t| ≤ C := hC t
      have hfac : 0 < (Nat.factorial (J - 1) : ℝ) := by positivity
      have hcoef : |(0 - t) ^ (J - 1) / (Nat.factorial (J - 1) : ℝ)| =
          |0 - t| ^ (J - 1) / (Nat.factorial (J - 1) : ℝ) := by
        rw [abs_div, abs_pow, abs_of_nonneg (by positivity :
          0 ≤ (Nat.factorial (J - 1) : ℝ))]
      calc
        ‖((0 - t) ^ (J - 1) / (Nat.factorial (J - 1) : ℝ)) •
              iteratedDeriv J f t‖ =
            (|0 - t| ^ (J - 1) / (Nat.factorial (J - 1) : ℝ)) *
              |iteratedDeriv J f t| := by
                rw [norm_smul, Real.norm_eq_abs, hcoef, Real.norm_eq_abs]
        _ ≤ (|w| ^ (J - 1) / (Nat.factorial (J - 1) : ℝ)) * C := by
              gcongr
        _ = (C / (Nat.factorial (J - 1) : ℝ)) * |w| ^ (J - 1) := by ring
    have hint : ‖∫ t in w..0,
          ((0 - t) ^ (J - 1) / (Nat.factorial (J - 1) : ℝ)) •
            iteratedDerivWithin J f s t‖ ≤
        (C / (Nat.factorial (J - 1) : ℝ)) * |w| ^ (J - 1) * |0 - w| := by
      calc
        _ ≤ ((C / (Nat.factorial (J - 1) : ℝ)) * |w| ^ (J - 1)) * |0 - w| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (by
            intro t ht
            apply hbound t
            simpa [uIcc] using Set.uIoc_subset_uIcc ht)
        _ = _ := rfl
    have hnorm : |reverseTaylor1D f J w - f 0| =
        ‖∫ t in w..0,
          ((0 - t) ^ (J - 1) / (Nat.factorial (J - 1) : ℝ)) •
            iteratedDerivWithin J f s t‖ := by
      calc
        |reverseTaylor1D f J w - f 0| = |f 0 - reverseTaylor1D f J w| := abs_sub_comm _ _
        _ = ‖∫ t in w..0,
              ((0 - t) ^ (J - 1) / (Nat.factorial (J - 1) : ℝ)) •
                iteratedDerivWithin J f s t‖ := by rw [hrem, Real.norm_eq_abs]
    rw [hnorm]
    have hzeroabs : |0 - w| = |w| := by rw [zero_sub, abs_neg]
    rw [hzeroabs] at hint
    calc
      ‖∫ t in w..0,
          ((0 - t) ^ (J - 1) / (Nat.factorial (J - 1) : ℝ)) •
            iteratedDerivWithin J f s t‖ ≤
          (C / (Nat.factorial (J - 1) : ℝ)) * |w| ^ (J - 1) * |w| := by
            exact hint
      _ = C * |w| ^ J / (Nat.factorial (J - 1) : ℝ) := by
        calc
          _ = (C / (Nat.factorial (J - 1) : ℝ)) *
              (|w| ^ (J - 1) * |w|) := by ring
          _ = (C / (Nat.factorial (J - 1) : ℝ)) * |w| ^ ((J - 1) + 1) := by
            rw [pow_succ]
          _ = C * |w| ^ J / (Nat.factorial (J - 1) : ℝ) := by
            rw [show (J - 1) + 1 = J by omega]
            ring
  · have hsum : reverseTaylor1D f J 0 = f 0 := by
      rw [reverseTaylor1D, Finset.sum_eq_single 0]
      · simp
      · intro j hj hne
        cases j with
        | zero => exact (hne rfl).elim
        | succ j => simp
      · intro h
        exact (h (Finset.mem_range.mpr hJ)).elim
    have hpow0 : (0 : ℝ) ^ J = 0 := zero_pow (Nat.ne_of_gt hJ)
    simp [hsum, hpow0]

theorem reverseTaylorError_value_bound {n : ℕ} (slot : Fin n) (J : ℕ)
    (hJ : 0 < J) (f : Space n → ℝ) (x : Space n) (hf : ContDiff ℝ ∞ f)
    (C : ℝ) (hC : ∀ y, ‖iteratedFDeriv ℝ J f y‖ ≤ C) :
    |reverseTaylorError slot J f x| ≤
      C * |x slot| ^ J / (Nat.factorial (J - 1) : ℝ) := by
  let u := transverseCenter slot x
  let w := x slot
  have hxUpdate : Function.update u slot w = x := by
    ext i
    by_cases hi : i = slot <;> simp [u, w, transverseCenter, hi]
  have hg : ContDiff ℝ ∞ (transverseLine slot u f) := by
    unfold transverseLine
    exact hf.comp (contDiff_update (𝕜 := ℝ) ∞ u slot)
  have hlineC : ∀ t, |iteratedDeriv J (transverseLine slot u f) t| ≤ C := by
    intro t
    rw [iteratedDeriv_transverseLine slot u J f t hf]
    have hjet := ambientJet_norm_le_iteratedFDeriv
      (List.replicate J slot) f (Function.update u slot t) hf
    have hlen : (List.replicate J slot).length = J := by simp
    have hC' : ‖iteratedFDeriv ℝ (List.replicate J slot).length f
        (Function.update u slot t)‖ ≤ C := by
      rw [hlen]
      exact hC (Function.update u slot t)
    simpa [Real.norm_eq_abs, List.length_replicate] using
      hjet.trans hC'
  have hTaylor : reverseTaylor1D (transverseLine slot u f) J w =
      reverseTaylor slot J f x := by
    unfold reverseTaylor1D reverseTaylor
    apply Finset.sum_congr rfl
    intro j hj
    rw [iteratedDeriv_transverseLine slot u j f w hf, ← hxUpdate]
    simp [w]
  have hcenter : transverseLine slot u f 0 = f u := by
    simp [transverseLine, u, transverseCenter]
  have h := reverseTaylor1D_bound hJ hg w C hlineC
  rw [hTaylor, hcenter] at h
  simpa [reverseTaylorError, u] using h

theorem reverseTaylorError_iteratedFDeriv_bound_global {n : ℕ} (slot : Fin n)
    (J m N : ℕ) (hJ : 0 < J) (hm : m ≤ J) (hN : J + m ≤ N)
    (f : Space n → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f)
    (hjets : ∀ r, r ≤ N → ∀ y, ‖iteratedFDeriv ℝ r f y‖ ≤ C)
    (s : Set (Space n)) (hs : IsOpen s)
    (hanalytic : ∀ y, y ∈ s → ContDiffAt ℝ ⊤ f y)
    (x : Space n) (hxS : x ∈ s) (hw : |x slot| ≤ 1) :
    ‖iteratedFDeriv ℝ m (reverseTaylorError slot J f) x‖ ≤
      C * reverseTaylorErrorConstant J m * |x slot| ^ (J - m) := by
  induction m generalizing N f C x with
  | zero =>
      have hjetJ : ∀ y, ‖iteratedFDeriv ℝ J f y‖ ≤ C := by
        intro y
        exact hjets J (by omega) y
      have hval := reverseTaylorError_value_bound slot J hJ f x hf C hjetJ
      have hfact : 1 ≤ (Nat.factorial (J - 1) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (J - 1))
      have hinv : (Nat.factorial (J - 1) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hfact
      calc
        ‖iteratedFDeriv ℝ 0 (reverseTaylorError slot J f) x‖ =
            |reverseTaylorError slot J f x| := by
              simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        _ ≤ C * |x slot| ^ J / (Nat.factorial (J - 1) : ℝ) := hval
        _ = (C * |x slot| ^ J) * (Nat.factorial (J - 1) : ℝ)⁻¹ := by ring
        _ ≤ C * |x slot| ^ J := by
              calc
                (C * |x slot| ^ J) * (Nat.factorial (J - 1) : ℝ)⁻¹ ≤
                    (C * |x slot| ^ J) * 1 :=
                      mul_le_mul_of_nonneg_left hinv (by positivity)
                _ = C * |x slot| ^ J := by ring
        _ = C * reverseTaylorErrorConstant J 0 * |x slot| ^ (J - 0) := by
              simp [reverseTaylorErrorConstant]
  | succ m ih =>
      have hmJ : m + 1 ≤ J := by simpa using hm
      have hNprev : J + m ≤ N - 1 := by omega
      have hmPrev : m ≤ J := by omega
      have hJetsPrev : ∀ r, r ≤ J + m → ∀ y, ‖iteratedFDeriv ℝ r f y‖ ≤ C := by
        intro r hr y
        exact hjets r (by omega) y
      have hKnonneg : 0 ≤ reverseTaylorErrorConstant J m :=
        reverseTaylorErrorConstant_nonneg J m
      have hBnonneg : 0 ≤ boundaryDerivativeConstant (J - 1) m :=
        boundaryDerivativeConstant_nonneg (J - 1) m
      have hconstSucc : reverseTaylorErrorConstant J (m + 1) =
          reverseTaylorErrorConstant J m + boundaryDerivativeConstant (J - 1) m := rfl
      have hpowShift : |x slot| ^ (J - m) ≤ |x slot| ^ (J - (m + 1)) := by
        apply pow_le_pow_of_le_one (abs_nonneg _) hw
        omega
      have hpowNonneg : 0 ≤ |x slot| ^ (J - (m + 1)) := pow_nonneg (abs_nonneg _) _
      have hR : ContDiff ℝ ∞ (reverseTaylorError slot J f) :=
        reverseTaylorError_contDiff slot J f hf
      have hfdR : ContDiff ℝ m (fderiv ℝ (reverseTaylorError slot J f)) :=
        hR.fderiv_right (m := m) (by simp)
      have hJetBoundsShort : ∀ r, r ≤ J + m → ∀ y,
          ‖iteratedFDeriv ℝ r f y‖ ≤ C := hJetsPrev
      have hcore : ContDiff ℝ ∞ (fun y =>
          reverseCoefficient slot (J - 1) y * ambientJet (List.replicate J slot) f y) := by
        have hc : ContDiff ℝ ∞ (reverseCoefficient slot (J - 1)) := by
          fun_prop [reverseCoefficient]
        have hj : ContDiff ℝ ∞ (ambientJet (List.replicate J slot) f) := by
          exact contDiffOn_univ.mp
            (ambientJet_contDiffOn isOpen_univ (List.replicate J slot) hf.contDiffOn)
        exact hc.mul hj
      have hCoreNorm := norm_reverseTaylorBoundary_le slot J m hJ (by omega) f x hf C hC
        hJetBoundsShort hw
      have hEvalBound : ∀ q : Fin (m + 1) → Space n,
          ‖iteratedFDeriv ℝ (m + 1) (reverseTaylorError slot J f) x q‖ ≤
            (C * reverseTaylorErrorConstant J (m + 1) *
              |x slot| ^ (J - (m + 1))) * ∏ i, ‖q i‖ := by
        intro q
        let u := Fin.init q
        let v := q (Fin.last m)
        let tv := transverseCenter slot v
        let hv := tangentDerivative slot f v
        let b := fun y => v slot *
          (reverseCoefficient slot (J - 1) y * ambientJet (List.replicate J slot) f y)
        have hhv : ContDiff ℝ ∞ hv := tangentDerivative_contDiff slot f v hf
        have hhvAnalytic : ∀ y, y ∈ s → ContDiffAt ℝ ⊤ hv y := by
          intro y hy
          have hAt := hanalytic y hy
          have hfdAt : ContDiffAt ℝ ⊤ (fderiv ℝ f) y := hAt.fderiv_right (by simp)
          have hconst : ContDiff ℝ ⊤ (fun _ : Space n => tv) := contDiff_const
          change ContDiffAt ℝ ⊤ (fun z => (fderiv ℝ f z) tv) y
          exact hfdAt.clm_apply (hconst.contDiffAt (x := y))
        have hhvJets : ∀ r, r ≤ N - 1 → ∀ y,
            ‖iteratedFDeriv ℝ r hv y‖ ≤ C * ‖tv‖ := by
          intro r hr y
          have htan := tangentDerivative_iteratedFDeriv_norm_le slot f v y r hf
          have hfj := hjets (r + 1) (by omega) y
          calc
            ‖iteratedFDeriv ℝ r hv y‖ ≤ ‖tv‖ * ‖iteratedFDeriv ℝ (r + 1) f y‖ := htan
            _ ≤ C * ‖tv‖ := by
              have := mul_le_mul_of_nonneg_left hfj (norm_nonneg tv)
              nlinarith
        have htvC : 0 ≤ C * ‖tv‖ := mul_nonneg hC (norm_nonneg tv)
        have hTanBound := ih (N := N - 1) (f := hv) (C := C * ‖tv‖)
          hmPrev hNprev htvC hhv hhvJets hhvAnalytic x hxS hw
        have hcoreSmooth : ContDiff ℝ ∞ (fun y =>
            reverseCoefficient slot (J - 1) y * ambientJet (List.replicate J slot) f y) := hcore
        have hb : ContDiff ℝ ∞ b := by
          change ContDiff ℝ ∞ (fun y => v slot *
            (reverseCoefficient slot (J - 1) y *
              ambientJet (List.replicate J slot) f y))
          fun_prop
        have hBvBound : ‖iteratedFDeriv ℝ m b x‖ ≤
            |v slot| * (C * boundaryDerivativeConstant (J - 1) m *
              |x slot| ^ (J - 1 - m)) := by
          change ‖iteratedFDeriv ℝ m (v slot • fun y =>
            reverseCoefficient slot (J - 1) y *
              ambientJet (List.replicate J slot) f y) x‖ ≤ _
          rw [iteratedFDeriv_const_smul_apply
            ((hcoreSmooth.contDiffAt (x := x)).of_le (by simp)),
            norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hCoreNorm (abs_nonneg _)
        have hrecFun : (fun y => fderiv ℝ (reverseTaylorError slot J f) y v) =ᶠ[𝓝 x]
            fun y => reverseTaylorError slot J hv y + b y := by
          filter_upwards [hs.mem_nhds hxS] with y hy
          simpa [hv, b, mul_assoc] using
            reverseTaylorError_fderiv_apply slot J hJ f y v hf (hanalytic y hy)
        have hdecomp :
            iteratedFDeriv ℝ m (fun y => fderiv ℝ (reverseTaylorError slot J f) y v) x u =
              iteratedFDeriv ℝ m (reverseTaylorError slot J hv) x u +
                iteratedFDeriv ℝ m b x u := by
          have hEqWithin : (fun y => fderiv ℝ (reverseTaylorError slot J f) y v) =ᶠ[𝓝[univ] x]
              (fun y => reverseTaylorError slot J hv y + b y) := by simpa using hrecFun
          have hIterEq :
              iteratedFDeriv ℝ m (fun y => fderiv ℝ (reverseTaylorError slot J f) y v) x =
                iteratedFDeriv ℝ m (fun y => reverseTaylorError slot J hv y + b y) x := by
            have h := hEqWithin.iteratedFDerivWithin_eq (𝕜 := ℝ) hrecFun.self_of_nhds m
            simpa only [iteratedFDerivWithin_univ] using h
          calc
            _ = (iteratedFDeriv ℝ m (fun y => reverseTaylorError slot J hv y + b y) x) u :=
              congrArg (fun L => L u) hIterEq
            _ = _ := congrArg (fun L => L u)
              (iteratedFDeriv_add_apply (i := m)
                (((reverseTaylorError_contDiff slot J hv hhv).contDiffAt (x := x)).of_le (by simp))
                ((hb.contDiffAt (x := x)).of_le (by simp)))
        have hDrec :
            (iteratedFDeriv ℝ (m + 1) (reverseTaylorError slot J f) x) q =
              iteratedFDeriv ℝ m (fun y => fderiv ℝ (reverseTaylorError slot J f) y v) x u := by
          rw [iteratedFDeriv_succ_apply_right]
          rw [iteratedFDeriv_clm_apply_const_apply hfdR (by simp)]
        have hprod : (∏ i : Fin (m + 1), ‖q i‖) =
            (∏ i : Fin m, ‖u i‖) * ‖v‖ := by
          rw [Fin.prod_univ_castSucc]
          rfl
        have hTv : ‖tv‖ ≤ ‖v‖ := norm_transverseCenter_le slot v
        have hvslot : |v slot| ≤ ‖v‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm v slot
        have hinitTan := (iteratedFDeriv ℝ m (reverseTaylorError slot J hv) x).le_opNorm u
        have hinitB := (iteratedFDeriv ℝ m b x).le_opNorm u
        have hTanEval :
            ‖iteratedFDeriv ℝ m (reverseTaylorError slot J hv) x u‖ ≤
              C * ‖tv‖ * reverseTaylorErrorConstant J m *
                |x slot| ^ (J - m) * ∏ i : Fin m, ‖u i‖ := by
          calc
            _ ≤ ‖iteratedFDeriv ℝ m (reverseTaylorError slot J hv) x‖ *
                  ∏ i : Fin m, ‖u i‖ := hinitTan
            _ ≤ (C * ‖tv‖ * reverseTaylorErrorConstant J m *
                  |x slot| ^ (J - m)) * ∏ i : Fin m, ‖u i‖ :=
                mul_le_mul_of_nonneg_right hTanBound (by positivity)
            _ = _ := by ring
        have hBoundaryEval :
            ‖iteratedFDeriv ℝ m b x u‖ ≤
              |v slot| * (C * boundaryDerivativeConstant (J - 1) m *
                |x slot| ^ (J - 1 - m)) * ∏ i : Fin m, ‖u i‖ := by
          calc
            _ ≤ ‖iteratedFDeriv ℝ m b x‖ * ∏ i : Fin m, ‖u i‖ := hinitB
            _ ≤ (|v slot| * (C * boundaryDerivativeConstant (J - 1) m *
                  |x slot| ^ (J - 1 - m))) * ∏ i : Fin m, ‖u i‖ :=
                mul_le_mul_of_nonneg_right hBvBound (by positivity)
            _ = _ := by ring
        calc
          ‖iteratedFDeriv ℝ (m + 1) (reverseTaylorError slot J f) x q‖ =
              ‖iteratedFDeriv ℝ m (reverseTaylorError slot J hv) x u +
                iteratedFDeriv ℝ m b x u‖ := by rw [hDrec, hdecomp]
          _ ≤ ‖iteratedFDeriv ℝ m (reverseTaylorError slot J hv) x u‖ +
              ‖iteratedFDeriv ℝ m b x u‖ := norm_add_le _ _
          _ ≤ (C * ‖tv‖ * reverseTaylorErrorConstant J m *
                |x slot| ^ (J - m) * ∏ i : Fin m, ‖u i‖) +
              (|v slot| * (C * boundaryDerivativeConstant (J - 1) m *
                |x slot| ^ (J - 1 - m)) * ∏ i : Fin m, ‖u i‖) := by
                exact add_le_add hTanEval hBoundaryEval
          _ ≤ C * (reverseTaylorErrorConstant J m +
              boundaryDerivativeConstant (J - 1) m) *
                |x slot| ^ (J - (m + 1)) *
                (∏ i : Fin m, ‖u i‖) * ‖v‖ := by
                  have hpowB : J - 1 - m = J - (m + 1) := by omega
                  rw [hpowB]
                  have hpowT : |x slot| ^ (J - m) ≤ |x slot| ^ (J - (m + 1)) := hpowShift
                  have hK : 0 ≤ reverseTaylorErrorConstant J m :=
                    reverseTaylorErrorConstant_nonneg J m
                  have hB : 0 ≤ boundaryDerivativeConstant (J - 1) m :=
                    boundaryDerivativeConstant_nonneg (J - 1) m
                  have hG : 0 ≤ ∏ i : Fin m, ‖u i‖ := by positivity
                  have hTanCoeff := mul_le_mul_of_nonneg_left hpowT (mul_nonneg hC hK)
                  have hTanCoeff' := mul_le_mul_of_nonneg_right hTanCoeff hG
                  have hBoundaryCoeff : 0 ≤ C * boundaryDerivativeConstant (J - 1) m *
                      |x slot| ^ (J - (m + 1)) *
                      ∏ i : Fin m, ‖u i‖ := by positivity
                  have hTan :
                      C * ‖tv‖ * reverseTaylorErrorConstant J m *
                          |x slot| ^ (J - m) * ∏ i : Fin m, ‖u i‖ ≤
                        C * reverseTaylorErrorConstant J m * |x slot| ^ (J - (m + 1)) *
                          (∏ i : Fin m, ‖u i‖) * ‖v‖ := by
                    calc
                      _ = (C * reverseTaylorErrorConstant J m * |x slot| ^ (J - m) *
                            (∏ i : Fin m, ‖u i‖)) * ‖tv‖ := by ring
                      _ ≤ (C * reverseTaylorErrorConstant J m * |x slot| ^ (J - (m + 1)) *
                            (∏ i : Fin m, ‖u i‖)) * ‖tv‖ :=
                          mul_le_mul_of_nonneg_right hTanCoeff' (norm_nonneg tv)
                      _ ≤ (C * reverseTaylorErrorConstant J m * |x slot| ^ (J - (m + 1)) *
                            (∏ i : Fin m, ‖u i‖)) * ‖v‖ :=
                          mul_le_mul_of_nonneg_left hTv (by positivity)
                  have hBoundary :
                      |v slot| * (C * boundaryDerivativeConstant (J - 1) m *
                        |x slot| ^ (J - (m + 1))) *
                          (∏ i : Fin m, ‖u i‖) ≤
                        C * boundaryDerivativeConstant (J - 1) m * |x slot| ^ (J - (m + 1)) *
                          (∏ i : Fin m, ‖u i‖) * ‖v‖ := by
                    calc
                      _ = (C * boundaryDerivativeConstant (J - 1) m *
                            |x slot| ^ (J - (m + 1)) *
                            (∏ i : Fin m, ‖u i‖)) * |v slot| := by ring
                      _ ≤ (C * boundaryDerivativeConstant (J - 1) m *
                            |x slot| ^ (J - (m + 1)) *
                            (∏ i : Fin m, ‖u i‖)) * ‖v‖ :=
                          mul_le_mul_of_nonneg_left hvslot hBoundaryCoeff
                  calc
                    _ ≤ C * reverseTaylorErrorConstant J m * |x slot| ^ (J - (m + 1)) *
                          (∏ i : Fin m, ‖u i‖) * ‖v‖ +
                        C * boundaryDerivativeConstant (J - 1) m *
                          |x slot| ^ (J - (m + 1)) *
                          (∏ i : Fin m, ‖u i‖) * ‖v‖ := add_le_add hTan hBoundary
                    _ = _ := by ring
          _ = (C * reverseTaylorErrorConstant J (m + 1) *
                |x slot| ^ (J - (m + 1))) * ∏ i : Fin (m + 1), ‖q i‖ := by
                  rw [hconstSucc, hprod]
                  ring
      have hnonneg : 0 ≤ C * reverseTaylorErrorConstant J (m + 1) *
          |x slot| ^ (J - (m + 1)) :=
        mul_nonneg (mul_nonneg hC (reverseTaylorErrorConstant_nonneg J (m + 1))) hpowNonneg
      apply ContinuousMultilinearMap.opNorm_le_bound
        (f := iteratedFDeriv ℝ (m + 1) (reverseTaylorError slot J f) x) hnonneg hEvalBound

noncomputable def patchOn {E : Type*} [TopologicalSpace E] (U : Set E) (b f : E → ℝ) :
    E → ℝ := by
  classical
  exact fun x => if x ∈ U then b x * f x else 0

theorem patchOn_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {b f : E → ℝ}
    (hb : ContDiff ℝ ∞ b) (hf : ContDiffOn ℝ ∞ f U)
    (hsupp : tsupport b ⊆ U) : ContDiff ℝ ∞ (patchOn U b f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · have hEq : patchOn U b f =ᶠ[𝓝 x] fun y => b y * f y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      simp [patchOn, hy]
    exact (hb.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))).congr_of_eventuallyEq hEq
  · have hnot : x ∉ tsupport b := fun h => hx (hsupp h)
    have hzero : (tsupport b)ᶜ ∈ 𝓝 x := (isClosed_tsupport b).isOpen_compl.mem_nhds hnot
    have hbzero : ∀ y, y ∉ tsupport b → b y = 0 := by
      intro y hy
      by_contra hne
      exact hy (subset_tsupport b (Function.mem_support.mpr hne))
    have hEq : patchOn U b f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hzero] with y hy
      simp [patchOn, hbzero y hy]
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq hEq

theorem patchOn_iteratedFDeriv_bound {n : ℕ} (U : Set (Space n)) (hU : IsOpen U)
    (b f : Space n → ℝ) (N : ℕ) (B F : ℝ) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hbSmooth : ContDiff ℝ ∞ b) (hfSmooth : ContDiffOn ℝ ∞ f U)
    (hsupp : tsupport b ⊆ U)
    (hb : ∀ i, i ≤ N → ∀ y, ‖iteratedFDeriv ℝ i b y‖ ≤ B)
    (hf : ∀ i, i ≤ N → ∀ y ∈ U, ‖iteratedFDeriv ℝ i f y‖ ≤ F) :
    ∀ i, i ≤ N → ∀ y,
      ‖iteratedFDeriv ℝ i (patchOn U b f) y‖ ≤ 1 + B * F * (2 : ℝ) ^ N := by
  classical
  intro i hi y
  let C := 1 + B * F * (2 : ℝ) ^ N
  by_cases hy : y ∈ U
  · have hEq : patchOn U b f =ᶠ[𝓝 y] fun z => b z * f z := by
      filter_upwards [hU.mem_nhds hy] with z hz
      simp [patchOn, hz]
    have hEqWithin : patchOn U b f =ᶠ[𝓝[univ] y] fun z => b z * f z := by
      simpa using hEq
    have hEqDeriv :
        iteratedFDeriv ℝ i (patchOn U b f) y =
          iteratedFDeriv ℝ i (fun z => b z * f z) y := by
      have h := hEqWithin.iteratedFDerivWithin_eq (𝕜 := ℝ)
        (by simp [patchOn, hy]) i
      simpa only [iteratedFDerivWithin_univ] using h
    rw [hEqDeriv]
    have hbWithin (j : ℕ) (hj : j ≤ N) :
        ‖iteratedFDerivWithin ℝ j b U y‖ ≤ B := by
      rw [iteratedFDerivWithin_of_isOpen j hU hy]
      exact hb j hj y
    have hfWithin (j : ℕ) (hj : j ≤ N) :
        ‖iteratedFDerivWithin ℝ j f U y‖ ≤ F := by
      rw [iteratedFDerivWithin_of_isOpen j hU hy]
      exact hf j hj y hy
    have hprod := norm_iteratedFDerivWithin_mul_le hbSmooth.contDiffOn hfSmooth
      hU.uniqueDiffOn hy (n := i) (by simp)
    have hsum :
        (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
          ‖iteratedFDerivWithin ℝ j b U y‖ *
          ‖iteratedFDerivWithin ℝ (i - j) f U y‖) ≤
        (2 : ℝ) ^ i * B * F := by
      calc
        _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B * F := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j ≤ i := by simpa using hj
          have hjB := hbWithin j (by omega)
          have hjF := hfWithin (i - j) ((Nat.sub_le i j).trans hi)
          have hchoose : 0 ≤ (i.choose j : ℝ) := by positivity
          calc
            _ ≤ (i.choose j : ℝ) * B *
                ‖iteratedFDerivWithin ℝ (i - j) f U y‖ := by
                  gcongr
            _ ≤ (i.choose j : ℝ) * B * F := by
                  gcongr
        _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * B * F := by
              calc
                _ = ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B * F := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring
                _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]
        _ = (2 : ℝ) ^ i * B * F := by
              have hchoose :
                  (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = (2 : ℝ) ^ i := by
                exact_mod_cast Nat.sum_range_choose i
              rw [hchoose]
    have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ N := by
      gcongr <;> norm_num
    have hprodGlobal :
        ‖iteratedFDeriv ℝ i (fun z => b z * f z) y‖ ≤
          ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
            ‖iteratedFDerivWithin ℝ j b U y‖ *
            ‖iteratedFDerivWithin ℝ (i - j) f U y‖ := by
      rw [← iteratedFDerivWithin_of_isOpen i hU hy]
      exact hprod
    calc
      ‖iteratedFDeriv ℝ i (fun z => b z * f z) y‖ ≤
          ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
            ‖iteratedFDerivWithin ℝ j b U y‖ *
            ‖iteratedFDerivWithin ℝ (i - j) f U y‖ := hprodGlobal
      _ ≤ (2 : ℝ) ^ i * B * F := hsum
      _ ≤ C := by
        have hmul := mul_le_mul_of_nonneg_right hpow (mul_nonneg hB hF)
        dsimp [C]
        nlinarith [hmul, mul_nonneg hB hF, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]
  · have hnot : y ∉ tsupport b := fun h => hy (hsupp h)
    have hzero : (tsupport b)ᶜ ∈ 𝓝 y := (isClosed_tsupport b).isOpen_compl.mem_nhds hnot
    have hbzero : ∀ z, z ∉ tsupport b → b z = 0 := by
      intro z hz
      by_contra hne
      exact hz (subset_tsupport b (Function.mem_support.mpr hne))
    have hEq : patchOn U b f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hzero] with z hz
      by_cases hzU : z ∈ U
      · simp [patchOn, hzU, hbzero z hz]
      · simp [patchOn, hzU]
    have hEqWithin : patchOn U b f =ᶠ[𝓝[univ] y] fun _ => (0 : ℝ) := by
      simpa using hEq
    have hEqDeriv : iteratedFDeriv ℝ i (patchOn U b f) y = 0 := by
      have h := hEqWithin.iteratedFDerivWithin_eq (𝕜 := ℝ)
        (by simp [patchOn, hy]) i
      simp only [iteratedFDerivWithin_univ] at h
      have hconst : iteratedFDeriv ℝ i (fun _ : Space n => (0 : ℝ)) y = 0 := by
        cases i with
        | zero => rfl
        | succ i =>
            exact congrFun
              (iteratedFDeriv_succ_const (𝕜 := ℝ) (E := Space n) (F := ℝ)
                i (0 : ℝ)) y
      rw [hconst] at h
      exact h
    calc
      ‖iteratedFDeriv ℝ i (patchOn U b f) y‖ = 0 := by rw [hEqDeriv]; simp
      _ ≤ 1 + B * F * (2 : ℝ) ^ N := by positivity

theorem ambientJet_congr_on {n : ℕ} {s : Set (Space n)} (hs : IsOpen s)
    (word : List (Fin n)) {f g : Space n → ℝ} (hfg : EqOn f g s) :
    EqOn (ambientJet word f) (ambientJet word g) s := by
  induction word generalizing f g with
  | nil => simpa [ambientJet] using hfg
  | cons i rest ih =>
      intro x hx
      have hrest : EqOn (ambientJet rest f) (ambientJet rest g) s := ih hfg
      have hEq : ambientJet rest f =ᶠ[𝓝 x] ambientJet rest g :=
        eventually_of_mem (hs.mem_nhds hx) fun y hy => hrest hy
      have hderiv := hEq.fderiv_eq (𝕜 := ℝ)
      simpa [ambientJet, coordinateVector] using
        congrArg (fun L : Space n →L[ℝ] ℝ => L (coordinateVector i)) hderiv

theorem reverseTaylor_congr_on {n : ℕ} {s : Set (Space n)} (hs : IsOpen s)
    (slot : Fin n) (J : ℕ) {f g : Space n → ℝ} (hfg : EqOn f g s) :
    EqOn (reverseTaylor slot J f) (reverseTaylor slot J g) s := by
  intro x hx
  unfold reverseTaylor
  apply Finset.sum_congr rfl
  intro j hj
  rw [ambientJet_congr_on hs (List.replicate j slot) hfg hx]

theorem reverseTaylorError_congr_on {n : ℕ} {s : Set (Space n)} (hs : IsOpen s)
    (slot : Fin n) (J : ℕ) {f g : Space n → ℝ} (hfg : EqOn f g s) :
    EqOn (reverseTaylorError slot J f) (reverseTaylorError slot J g)
      (s ∩ transverseCenter slot ⁻¹' s) := by
  intro x hx
  simp only [reverseTaylorError]
  rw [reverseTaylor_congr_on hs slot J hfg hx.1, hfg hx.2]

theorem dist_transverseCenter {n : ℕ} (slot : Fin n) (x : Space n) :
    dist x (transverseCenter slot x) = |x slot| := by
  rw [dist_eq_norm]
  have hsub : x - transverseCenter slot x = x slot • coordinateVector slot := by
    ext i
    by_cases hi : i = slot
    · subst i
      simp [transverseCenter, coordinateVector]
    · simp [transverseCenter, coordinateVector, hi]
  rw [hsub, norm_smul]
  simp [coordinateVector, Pi.norm_single, Real.norm_eq_abs]

end Hilbert16.EliminationBounds

namespace Hilbert16.Blueprint.Packages

open Filter
open Set
open scoped ContDiff Topology
open Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationBounds

theorem reverse_taylor_atom_proof {n : ℕ} (A : BoundedTaylorField n)
    (r : NumericalWidth) (M : ℝ) (hM : 0 < M) (k T J : ℕ)
    (hJ : T + k ≤ J) (hJpositive : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, ∀ x : Space n,
      transverseCenter A.slot x ∈ Metric.ball (A.anchor q) (A.room / 2) →
      |x A.slot| ≤ M * r.value q →
      x ∈ A.domain q ∧ ∀ j : ℕ, j ≤ k →
        ‖iteratedFDeriv ℝ j
          (fun y => reverseTaylor A.slot J (A.function q) y -
            A.function q (transverseCenter A.slot y)) x‖ ≤ C * r.value q ^ T := by
  classical
  let N := J + k
  let rin : ℝ := A.room * (3 / 4 : ℝ)
  let rout : ℝ := A.room * (7 / 8 : ℝ)
  have hrinPos : 0 < rin := by
    dsimp [rin]
    exact mul_pos A.room_positive (by norm_num : (0 : ℝ) < 3 / 4)
  have hrinRout : rin < rout := by
    dsimp [rin, rout]
    nlinarith [A.room_positive]
  have hroutRoom : rout < A.room := by
    dsimp [rout]
    nlinarith [A.room_positive]
  have hrinRoom : rin < A.room := lt_trans hrinRout hroutRoom
  let bump0 : ContDiffBump (0 : Space n) := ⟨rin, rout, hrinPos, hrinRout⟩
  obtain ⟨B, hB, hBumpBound⟩ :=
    bump0.hasCompactSupport.exists_bound_iteratedFDeriv bump0.contDiff N
  let fieldBound : ℕ → ℝ := fun s => Classical.choose (A.jet_bounds s)
  have hfieldBoundPos (s : ℕ) : 0 < fieldBound s := by
    dsimp [fieldBound]
    exact (Classical.choose_spec (A.jet_bounds s)).1
  have hfieldBound (s : ℕ) : ∀ q y, y ∈ A.domain q →
      ‖iteratedFDeriv ℝ s (A.function q) y‖ ≤ fieldBound s := by
    intro q y hy
    dsimp [fieldBound]
    exact (Classical.choose_spec (A.jet_bounds s)).2 q y hy
  let fieldC : ℝ := 1 + ∑ s ∈ Finset.range (N + 1), fieldBound s
  have hfieldCpos : 0 < fieldC := by
    have hsum : 0 ≤ ∑ s ∈ Finset.range (N + 1), fieldBound s :=
      Finset.sum_nonneg fun s hs => (hfieldBoundPos s).le
    dsimp [fieldC]
    linarith
  have hfieldCbound (s : ℕ) (hs : s ≤ N) : fieldBound s ≤ fieldC := by
    have hsum := Finset.single_le_sum (f := fieldBound)
      (fun t ht => (hfieldBoundPos t).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
    dsimp [fieldC]
    linarith
  let errorC : ℝ := 1 +
    ∑ j ∈ Finset.range (k + 1), reverseTaylorErrorConstant J j
  have herrorCpos : 0 < errorC := by
    have hsum : 0 ≤
        ∑ j ∈ Finset.range (k + 1), reverseTaylorErrorConstant J j :=
      Finset.sum_nonneg fun j hj => reverseTaylorErrorConstant_nonneg J j
    dsimp [errorC]
    linarith
  have herrorCbound (j : ℕ) (hj : j ≤ k) :
      reverseTaylorErrorConstant J j ≤ errorC := by
    have hsum := Finset.single_le_sum
      (f := fun i => reverseTaylorErrorConstant J i)
      (fun i hi => (reverseTaylorErrorConstant_nonneg J i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    dsimp [errorC]
    linarith
  let Mbar : ℝ := max M 1
  have hMbarM : M ≤ Mbar := le_max_left _ _
  have hMbarOne : 1 ≤ Mbar := le_max_right _ _
  let globalC : ℝ := 1 + B * fieldC * (2 : ℝ) ^ N
  have hglobalCpos : 0 < globalC := by dsimp [globalC]; positivity
  have hglobalCnonneg : 0 ≤ globalC := hglobalCpos.le
  let C : ℝ := globalC * errorC * Mbar ^ J
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hscaledTendsto : Tendsto (fun q => M * r.value q) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul r.tends_zero :
      Tendsto (fun q => M * r.value q) atTop (𝓝 (M * 0)))
  have hthreshold : 0 < min (A.room / 8) (1 : ℝ) := by
    apply lt_min
    · exact div_pos A.room_positive (by norm_num)
    · norm_num
  have hsmall : ∀ᶠ q in atTop, M * r.value q < min (A.room / 8) (1 : ℝ) :=
    hscaledTendsto.eventually (Iio_mem_nhds hthreshold)
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hsmall] with q hq
  intro x hxCenter hxWidth
  have hwidthRoom : M * r.value q < A.room / 8 :=
    lt_of_lt_of_le hq (min_le_left _ _)
  have hwidthOne : M * r.value q < 1 :=
    lt_of_lt_of_le hq (min_le_right _ _)
  have hcenterDist :
      dist (transverseCenter A.slot x) (A.anchor q) < A.room / 2 :=
    Metric.mem_ball.mp hxCenter
  have hxDist : dist x (A.anchor q) < rin := by
    calc
      dist x (A.anchor q) ≤
          dist x (transverseCenter A.slot x) +
            dist (transverseCenter A.slot x) (A.anchor q) := dist_triangle _ _ _
      _ = |x A.slot| + dist (transverseCenter A.slot x) (A.anchor q) := by
        rw [dist_transverseCenter]
      _ ≤ M * r.value q + dist (transverseCenter A.slot x) (A.anchor q) :=
        by gcongr
      _ < A.room / 8 + A.room / 2 := add_lt_add_of_le_of_lt (le_of_lt hwidthRoom) hcenterDist
      _ < rin := by dsimp [rin]; nlinarith [A.room_positive]
  let S : Set (Space n) := Metric.ball (A.anchor q) rin
  have hSopen : IsOpen S := Metric.isOpen_ball
  have hxS : x ∈ S := Metric.mem_ball.mpr hxDist
  have hcenterSmooth : ContDiff ℝ ∞ (transverseCenter A.slot) := by
    have hfun : transverseCenter A.slot = fun y i => if i = A.slot then 0 else y i := by
      funext y i
      by_cases hi : i = A.slot <;> simp [transverseCenter, hi]
    rw [hfun, contDiff_pi]
    intro i
    by_cases hi : i = A.slot
    · subst i
      simp
      fun_prop
    · simp [hi]
      fun_prop
  have hcenterStable : ∀ y, y ∈ S → transverseCenter A.slot y ∈ S := by
    intro y hy
    have hyNorm : ‖y - A.anchor q‖ < rin := by
      simpa [S, Metric.mem_ball, dist_eq_norm] using hy
    have hproj : transverseCenter A.slot y - A.anchor q =
        transverseCenter A.slot (y - A.anchor q) := by
      ext i
      by_cases hi : i = A.slot
      · subst i
        simp [transverseCenter, A.center_zero q]
      · simp [transverseCenter, hi]
    have hnorm :
        ‖transverseCenter A.slot y - A.anchor q‖ ≤ ‖y - A.anchor q‖ := by
      rw [hproj]
      exact norm_transverseCenter_le A.slot (y - A.anchor q)
    apply Metric.mem_ball.mpr
    simpa [S, dist_eq_norm] using hnorm.trans_lt hyNorm
  have hxDomain : x ∈ A.domain q := by
    apply A.room_inside q
    apply Metric.ball_subset_ball (le_of_lt hrinRoom)
    exact hxS
  let bumpQ : ContDiffBump (A.anchor q) := ⟨rin, rout, hrinPos, hrinRout⟩
  have hbumpShift : (bumpQ : Space n → ℝ) = fun y => bump0 (y - A.anchor q) := by
    funext y
    simp [bumpQ, bump0, ContDiffBump.apply]
  have hbumpSmooth : ContDiff ℝ ∞ (bumpQ : Space n → ℝ) := bumpQ.contDiff
  have hbumpSupport : tsupport (bumpQ : Space n → ℝ) ⊆ A.domain q := by
    rw [bumpQ.tsupport_eq]
    exact (Metric.closedBall_subset_ball hroutRoom).trans (A.room_inside q)
  have hbumpBound : ∀ i, i ≤ N → ∀ y,
      ‖iteratedFDeriv ℝ i (bumpQ : Space n → ℝ) y‖ ≤ B := by
    intro i hi y
    rw [hbumpShift, iteratedFDeriv_comp_sub]
    exact hBumpBound i hi (y - A.anchor q)
  have hfieldLocal : ∀ i, i ≤ N → ∀ y ∈ A.domain q,
      ‖iteratedFDeriv ℝ i (A.function q) y‖ ≤ fieldC := by
    intro i hi y hy
    exact (hfieldBound i q y hy).trans (hfieldCbound i hi)
  have hfieldSmooth : ContDiffOn ℝ ∞ (A.function q) (A.domain q) :=
    (A.smooth q).of_le (by simp)
  let g : Space n → ℝ := patchOn (A.domain q) (bumpQ : Space n → ℝ) (A.function q)
  have hgSmooth : ContDiff ℝ ∞ g := by
    dsimp [g]
    exact patchOn_contDiff (A.domain_open q) hbumpSmooth hfieldSmooth hbumpSupport
  have hgJets : ∀ i, i ≤ N → ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ globalC := by
    intro i hi y
    have h := patchOn_iteratedFDeriv_bound (A.domain q) (A.domain_open q)
      (bumpQ : Space n → ℝ) (A.function q) N B fieldC hB hfieldCpos.le
      hbumpSmooth hfieldSmooth hbumpSupport hbumpBound hfieldLocal i hi y
    simpa [g, globalC] using h
  have hfg : EqOn g (A.function q) S := by
    intro y hy
    have hyRoom : y ∈ Metric.ball (A.anchor q) A.room :=
      Metric.ball_subset_ball (le_of_lt hrinRoom) hy
    have hyDomain : y ∈ A.domain q := A.room_inside q hyRoom
    have hyClosed : y ∈ Metric.closedBall (A.anchor q) rin :=
      Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le
    have hbumpOne := bumpQ.one_of_mem_closedBall hyClosed
    simp [g, patchOn, hyDomain, hbumpOne]
  have hgAnalytic : ∀ y, y ∈ S → ContDiffAt ℝ ⊤ g y := by
    intro y hy
    have hyRoom : y ∈ Metric.ball (A.anchor q) A.room :=
      Metric.ball_subset_ball (le_of_lt hrinRoom) hy
    have hyDomain : y ∈ A.domain q := A.room_inside q hyRoom
    have hfAt : ContDiffAt ℝ ⊤ (A.function q) y :=
      (A.smooth q).contDiffAt ((A.domain_open q).mem_nhds hyDomain)
    have hEq : g =ᶠ[𝓝 y] A.function q :=
      eventually_of_mem (hSopen.mem_nhds hy) fun z hz => hfg hz
    exact hfAt.congr_of_eventuallyEq hEq
  have hVopen : IsOpen (S ∩ transverseCenter A.slot ⁻¹' S) :=
    hSopen.inter (hSopen.preimage hcenterSmooth.continuous)
  have hxV : x ∈ S ∩ transverseCenter A.slot ⁻¹' S :=
    ⟨hxS, hcenterStable x hxS⟩
  have herrorEqOn := reverseTaylorError_congr_on hSopen A.slot J hfg
  have herrorEqNear : reverseTaylorError A.slot J g =ᶠ[𝓝 x]
      reverseTaylorError A.slot J (A.function q) := by
    filter_upwards [hVopen.mem_nhds hxV] with y hy
    exact herrorEqOn hy
  have hderivEq (j : ℕ) :
      iteratedFDeriv ℝ j (reverseTaylorError A.slot J g) x =
        iteratedFDeriv ℝ j (reverseTaylorError A.slot J (A.function q)) x := by
    have hWithin : reverseTaylorError A.slot J g =ᶠ[𝓝[univ] x]
        reverseTaylorError A.slot J (A.function q) := by
      simpa using herrorEqNear
    have h := hWithin.iteratedFDerivWithin_eq (𝕜 := ℝ)
      herrorEqNear.self_of_nhds j
    simpa only [iteratedFDerivWithin_univ] using h
  have hMbarPower (d : ℕ) (hd : d ≤ J) : M ^ d ≤ Mbar ^ J := by
    calc
      M ^ d ≤ Mbar ^ d := pow_le_pow_left₀ (le_of_lt hM) hMbarM d
      _ ≤ Mbar ^ J := by gcongr
  have hlocalPower (j : ℕ) (hj : j ≤ k) :
      |x A.slot| ^ (J - j) ≤ Mbar ^ J * r.value q ^ T := by
    have hdJ : J - j ≤ J := Nat.sub_le _ _
    have hTd : T ≤ J - j := by omega
    have hrpos : 0 ≤ r.value q := (r.positive q).le
    have hrpow : r.value q ^ (J - j) ≤ r.value q ^ T :=
      pow_le_pow_of_le_one hrpos (r.small q) hTd
    have hMpower := hMbarPower (J - j) hdJ
    calc
      |x A.slot| ^ (J - j) ≤ (M * r.value q) ^ (J - j) :=
        pow_le_pow_left₀ (abs_nonneg _) hxWidth _
      _ = M ^ (J - j) * r.value q ^ (J - j) := by rw [mul_pow]
      _ ≤ Mbar ^ J * r.value q ^ T :=
        mul_le_mul hMpower hrpow (pow_nonneg hrpos _) (pow_nonneg (by positivity) _)
  have hTangentBound (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDeriv ℝ j (reverseTaylorError A.slot J (A.function q)) x‖ ≤
        C * r.value q ^ T := by
    have hglobal := reverseTaylorError_iteratedFDeriv_bound_global A.slot J j N
      hJpositive (by omega) (by dsimp [N]; omega) g globalC hglobalCnonneg hgSmooth
      hgJets S hSopen hgAnalytic x hxS (le_trans hxWidth (le_of_lt hwidthOne))
    have hconst := herrorCbound j hj
    calc
      ‖iteratedFDeriv ℝ j (reverseTaylorError A.slot J (A.function q)) x‖ =
          ‖iteratedFDeriv ℝ j (reverseTaylorError A.slot J g) x‖ := by rw [hderivEq j]
      _ ≤ globalC * reverseTaylorErrorConstant J j * |x A.slot| ^ (J - j) := hglobal
      _ ≤ globalC * errorC * |x A.slot| ^ (J - j) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hconst hglobalCnonneg) (pow_nonneg (abs_nonneg _) _)
      _ ≤ C * r.value q ^ T := by
        have hpow := hlocalPower j hj
        dsimp [C]
        calc
          globalC * errorC * |x A.slot| ^ (J - j) ≤
              globalC * errorC * (Mbar ^ J * r.value q ^ T) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = globalC * errorC * Mbar ^ J * r.value q ^ T := by ring
  refine ⟨hxDomain, ?_⟩
  intro j hj
  have hbound := hTangentBound j hj
  change ‖iteratedFDeriv ℝ j (reverseTaylorError A.slot J (A.function q)) x‖ ≤ _
  exact hbound

#print axioms reverse_taylor_atom_proof

end Hilbert16.Blueprint.Packages
