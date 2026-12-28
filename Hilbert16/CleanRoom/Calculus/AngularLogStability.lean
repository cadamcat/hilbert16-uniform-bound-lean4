import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLeadingMass
import Hilbert16.CleanRoom.Calculus.AngularPerturbationMargin
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PackageProofs.BackgroundSensitivity.ExponentialDifference
/-! # Pointwise stability of triangular logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open Hilbert16.PackageProofs.BackgroundSensitivity
open Filter
open scoped Topology

/-- On a common broad column, the actual triangular logarithms are controlled
by a finite, small discrepancy in the backgrounds. Only the reference
logarithms need a real-part estimate. Downward induction supplies the same
upper bound with one unit of extra slack for the perturbed logarithms.
See `02-flags.tex:735–774` and `04-calculus.tex:795–812`. -/
theorem bandLog_perturbation_of_leading_bound {m k : ℕ} {F : FlagSignature m k}
    {P Q : FreePath F} {reference : BandDetermination P} {actual : BandDetermination Q} {z : ℂ}
    (href : z ∈ reference.domain) (hact : z ∈ actual.domain) (freeAt : Q.freeLog z = P.freeLog z)
    {band : Fin m}
    {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (rates : ∀ i, band ≤ i → 1 ≤ P.rate i z.re ∧ P.rate i z.re ≤ P.rate band z.re)
    (mass : ∀ i, band ≤ i → i ∉ Set.range F.freeNode →
      (∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l z.re) * P.rate l z.re)) ≤
        K * P.rate i z.re)
    (refRe : ∀ i, band ≤ i → (reference.logarithm i z).re ≤ P.referenceLog i z.re + 1)
    (background : ∀ i, band ≤ i → ‖actual.background z i - reference.background z i‖ ≤ δ)
    (small : (1 + Real.exp 2 * K) ^ m * P.rate band z.re * δ ≤ 1) :
    ∀ i, band ≤ i →
      ‖actual.logarithm i z - reference.logarithm i z‖ ≤
        (1 + Real.exp 2 * K) ^ (m - i.val) * P.rate i z.re * δ := by
  let base := 1 + Real.exp 2 * K
  have base_ge : 1 ≤ base := le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hK)
  have base_pos : 0 < base := zero_lt_one.trans_le base_ge
  have key : ∀ d (i : Fin m), m - i.val = d → band ≤ i →
      ‖actual.logarithm i z - reference.logarithm i z‖ ≤ base ^ d * P.rate i z.re * δ := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i depth hi
      by_cases free : i ∈ Set.range F.freeNode
      · obtain ⟨l, rfl⟩ := free
        rw [actual.free_identity z hact l, reference.free_identity z href l, freeAt, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg (pow_nonneg base_pos.le _) (zero_le_one.trans (rates _ hi).1)) hδ
      have dpos : 0 < d := by omega
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero dpos.ne'
      have child (l : Fin m) (hl : i < l) :
          ‖actual.logarithm l z - reference.logarithm l z‖ ≤ base ^ e * P.rate l z.re * δ := by
        have later : i.val < l.val := Fin.lt_def.mp hl
        have hle : m - l.val ≤ e := by omega
        exact (ih (m - l.val) (by omega) l rfl (hi.trans hl.le)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base_ge hle)
              (zero_le_one.trans (rates _ (hi.trans hl.le)).1)) hδ)
      have actualRe (l : Fin m) (hl : i < l) :
          (actual.logarithm l z).re ≤ P.referenceLog l z.re + 2 := by
        have hsmall : base ^ e * P.rate l z.re * δ ≤ 1 := by
          apply le_trans _ small
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_right₀ base_ge (by omega : e ≤ m))
              (rates l (hi.trans hl.le)).2 (zero_le_one.trans (rates l (hi.trans hl.le)).1)
              (pow_nonneg base_pos.le _)) hδ
        have re_le := (le_abs_self (actual.logarithm l z - reference.logarithm l z).re).trans
          (Complex.abs_re_le_norm _)
        have hdiff := re_le.trans ((child l hl).trans hsmall)
        rw [Complex.sub_re] at hdiff
        linarith [refRe l (hi.trans hl.le)]
      have terms (l : Fin m) :
          ‖(F.coefficient i l : ℂ) *
              (Complex.exp (actual.logarithm l z) - Complex.exp (reference.logarithm l z))‖ ≤
            (Real.exp 2 * base ^ e * δ) *
              (|F.coefficient i l| * (Real.exp (P.referenceLog l z.re) * P.rate l z.re)) := by
        by_cases hl : i < l
        · have refLe : (reference.logarithm l z).re ≤ P.referenceLog l z.re + 2 :=
            (refRe l (hi.trans hl.le)).trans (by linarith)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc
            _ ≤ |F.coefficient i l| *
                (Real.exp (P.referenceLog l z.re + 2) * (base ^ e * P.rate l z.re * δ)) :=
              mul_le_mul_of_nonneg_left
                ((norm_exp_sub_exp_le_of_re_le (actualRe l hl) refLe).trans
                  (mul_le_mul_of_nonneg_left (child l hl) (Real.exp_pos _).le)) (abs_nonneg _)
            _ = _ := by rw [Real.exp_add]; ring
        · simp [F.triangular i l (not_lt.mp hl)]
      rw [actual.dependency_identity z hact i free, reference.dependency_identity z href i free]
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
      simp only [← mul_sub]
      calc
        _ ≤ (∑ l, ‖(F.coefficient i l : ℂ) *
                  (Complex.exp (actual.logarithm l z) - Complex.exp (reference.logarithm l z))‖) + δ :=
          (norm_add_le _ _).trans
            (add_le_add (norm_sum_le _ _) (background i hi))
        _ ≤ (Real.exp 2 * base ^ e * δ) *
              (∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l z.re) * P.rate l z.re)) + δ := by
          rw [Finset.mul_sum]
          exact add_le_add (Finset.sum_le_sum fun l _ => terms l) le_rfl
        _ ≤ (Real.exp 2 * base ^ e * δ) * (K * P.rate i z.re) +
            (base ^ e * P.rate i z.re * δ) := by
          apply add_le_add (mul_le_mul_of_nonneg_left (mass i hi free) (by positivity))
          have h : 1 ≤ base ^ e * P.rate i z.re :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ base_ge) (rates i hi).1
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h hδ
        _ = base ^ e.succ * P.rate i z.re * δ := by rw [pow_succ]; dsimp only [base]; ring
  exact fun i hi => key (m - i.val) i rfl hi

#print axioms bandLog_perturbation_of_leading_bound

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Choose the background agreement order before the numerical discrepancy
constant. At one finite threshold for the reference family the resulting
logarithm perturbation fits any prescribed polynomial margin of the band.
See `02-flags.tex:735–774` and `04-calculus.tex:795–812,827–831`. -/
theorem controlledFamily_logPerturbation_le_margin (A : ControlledPacketTests F b R ι)
    (band : Fin m) (margin speedMargin : ℕ) :
    ∃ degree : ℕ, 2 ≤ degree ∧ ∀ (L ε : ℝ), 0 ≤ L → 0 < ε →
      ∃ H : RateThreshold m, CommonFar A H ∧
        ∀ a sign z, z ∈ ((A.test a).geometry.room sign band).domain →
        H.Ready (A.test a).path z.re →
        ∀ (Q : FreePath F) (D : BandDetermination Q), z ∈ D.domain →
        Q.freeLog z = (A.test a).path.freeLog z →
        (∀ l, band ≤ l → ‖D.background z l -
          ((A.test a).geometry.determination sign band).background z l‖ ≤ L * |z.im| ^ degree) →
        ∀ l, band ≤ l → ‖D.logarithm l z -
          ((A.test a).geometry.determination sign band).logarithm l z‖ ≤
          ε / ((1 + (A.test a).path.referenceLog band z.re) ^ margin *
            ((A.test a).path.rate band z.re) ^ speedMargin) := by
  obtain ⟨degree, degree_ge, cutoff⟩ := angularLogPerturbation_le_polynomialMargin A band band
    le_rfl 0 margin speedMargin
  refine ⟨degree, degree_ge, fun L ε hL hε => ?_⟩
  obtain ⟨K, hK, Hmass, commonMass, leading⟩ := controlledFamily_leadingMass A
  let base : ℝ := 1 + Real.exp 2 * K
  have base_ge : 1 ≤ base := le_add_of_nonneg_right (by positivity)
  have base_pos : 0 < base := zero_lt_one.trans_le base_ge
  let allowed := min 1 ε
  have allowed_pos : 0 < allowed := lt_min zero_lt_one hε
  obtain ⟨Hmargin, commonMargin, squeeze⟩ := cutoff (base ^ m * L) allowed
    (mul_nonneg (pow_nonneg base_pos.le _) hL) allowed_pos
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (Iio_mem_nhds one_pos))
  let last : Fin m := ⟨m - 1, by have := band.isLt; omega⟩
  let timeFloor : RateExpression m × ℝ := (.logarithm last, Real.exp U)
  let H : RateThreshold m := ⟨timeFloor :: (Hmass.comparisons ++ Hmargin.comparisons)⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    change e ∈ timeFloor :: (Hmass.comparisons ++ Hmargin.comparisons) at he
    rcases List.mem_cons.mp he with same | tail
    · subst e
      exact Or.inl ⟨last, rfl⟩
    · exact (List.mem_append.mp tail).elim (commonMass e) (commonMargin e)
  intro a sign z inside ready Q D hD freeAt background l retained
  let T := A.test a
  let G := T.geometry
  let r := T.path.rate band z.re
  let δ := L * |z.im| ^ degree
  let divisor := (1 + T.path.referenceLog band z.re) ^ margin * r ^ speedMargin
  have hδ : 0 ≤ δ := mul_nonneg hL (pow_nonneg (abs_nonneg _) _)
  have massReady : Hmass.Ready T.path z.re := fun e he =>
    ready e (List.mem_cons_of_mem _ (List.mem_append_left _ he))
  have marginReady : Hmargin.Ready T.path z.re := fun e he =>
    ready e (List.mem_cons_of_mem _ (List.mem_append_right _ he))
  have started : G.commonStart < z.re := (G.common_start sign band) ▸ inside.1
  have pathStarted : T.path.start < z.re := G.path_start.trans_lt started
  have sameLast : last = T.path.smallestNode := by
    apply Fin.ext
    have := T.path.smallest_last
    dsimp [last]
    omega
  have clock : Real.exp U ≤ T.path.referenceLog last z.re := ready timeFloor List.mem_cons_self
  rw [sameLast, T.path.smallest_log z.re pathStarted] at clock
  have error_lt : A.geometry_error.value z.re < 1 := hU z.re (Real.exp_le_exp.mp clock)
  have angularError : G.error.value z.re ≤ 1 :=
    (A.geometry_error_bound a z.re (T.cut_le_re_of_mem_room inside)).trans error_lt.le
  have referenceRe (i : Fin m) (hi : band ≤ i) :
      ((G.determination sign band).logarithm i z).re ≤ T.path.referenceLog i z.re + 1 := by
    have reError := (abs_le.mp (G.angular_real sign band i z hi inside)).2
    linarith
  obtain ⟨rate_ge, mass⟩ := leading a sign band z inside massReady
  have rate_le (i : Fin m) (hi : band ≤ i) : T.path.rate i z.re ≤ r := by
    rcases lt_or_eq_of_le hi with later | same
    · exact (G.real_rate_order sign band band i z.re inside.1 later).le
    · simp [r, same]
  have angle : base ^ m * r * δ ≤ allowed / divisor := by
    have paid := squeeze a sign z inside marginReady
    simp only [pow_zero, mul_one] at paid
    convert paid using 1 <;> dsimp only [r, δ, divisor] <;> ring
  have divisor_ge : 1 ≤ divisor := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [G.reference_positive sign band band z.re inside.1]))
    (one_le_pow₀ (rate_ge band))
  have divisor_pos : 0 < divisor := zero_lt_one.trans_le divisor_ge
  have small : base ^ m * r * δ ≤ 1 := angle.trans
    ((div_le_self allowed_pos.le divisor_ge).trans (min_le_left _ _))
  have comparison := bandLog_perturbation_of_leading_bound
    (G.domain_inside sign band inside) hD freeAt hK.le hδ
    (fun i hi => ⟨rate_ge i, rate_le i hi⟩) (fun i _ dep => mass i dep) referenceRe background small l retained
  refine comparison.trans (le_trans ?_ (angle.trans ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ base_ge (Nat.sub_le _ _)) (rate_le l retained)
        (zero_le_one.trans (rate_ge l)) (pow_nonneg base_pos.le _)) hδ
  · exact div_le_div_of_nonneg_right (min_le_right _ _) divisor_pos.le

#print axioms controlledFamily_logPerturbation_le_margin

end Hilbert16.CleanRoom
