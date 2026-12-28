import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
/-!
# Finite triangular sensitivity of adjacent backgrounds

Exact triangular identities propagate background differences through the
retained later logarithms with one fixed exponential multiplier.
Source: 02-flags.tex:753–764; 03-separation.tex:1316–1326.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Hilbert16.Blueprint Set
open scoped BigOperators

/-- The exponential is Lipschitz with constant exp R on the left half-plane
Re z ≤ R. Endpoint real-part bounds therefore suffice. -/
theorem probe_exp_difference {x y : ℂ} {R : ℝ}
    (hx : x.re ≤ R) (hy : y.re ≤ R) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp R * ‖x - y‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := {z : ℂ | z.re ≤ R})
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by simpa only [Complex.norm_exp] using Real.exp_le_exp.mpr hz)
    (convex_halfSpace_re_le R) hy hx

/-- A nonnegative triangular recurrence on a retained suffix has a finite
power bound, with only its row sum and background bound as parameters. -/
private theorem probe_triangular_recurrence {m : ℕ} (a : Fin m → Fin m → ℝ)
    (d b : Fin m → ℝ) (base : Fin m) {K B : ℝ}
    (ha : ∀ i l, 0 ≤ a i l) (htri : ∀ i l, l ≤ i → a i l = 0)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hrow : ∀ i, base ≤ i → (∑ l, a i l) ≤ K)
    (hbackground : ∀ i, base ≤ i → b i ≤ B)
    (hrec : ∀ i, base ≤ i → d i ≤ (∑ l, a i l * d l) + b i) :
    ∀ i, base ≤ i → d i ≤ B * (1 + K) ^ (m - i.val) := by
  have hR : 1 ≤ 1 + K := by linarith
  have h : ∀ t : ℕ, ∀ i : Fin m, m - i.val = t → base ≤ i →
      d i ≤ B * (1 + K) ^ (m - i.val) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro i hit hbase
      have hsum : (∑ l, a i l * d l) ≤
          (∑ l, a i l) * (B * (1 + K) ^ (m - i.val - 1)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro l _
        by_cases hil : i < l
        · have hlt : m - l.val < t := by have := l.isLt; change i.val < l.val at hil; omega
          have hb := ih _ hlt l rfl (hbase.trans hil.le)
          have hpow : (1 + K) ^ (m - l.val) ≤ (1 + K) ^ (m - i.val - 1) :=
            pow_le_pow_right₀ hR (by change i.val < l.val at hil; omega)
          exact mul_le_mul_of_nonneg_left
            (hb.trans (mul_le_mul_of_nonneg_left hpow hB)) (ha i l)
        · simp only [htri i l (le_of_not_gt hil), zero_mul, le_refl]
      have hpower : 0 ≤ B * (1 + K) ^ (m - i.val - 1) :=
        mul_nonneg hB (pow_nonneg (by linarith) _)
      have hBpower : B ≤ B * (1 + K) ^ (m - i.val - 1) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hR) hB
      calc
        d i ≤ (∑ l, a i l * d l) + b i := hrec i hbase
        _ ≤ (∑ l, a i l) * (B * (1 + K) ^ (m - i.val - 1)) + B :=
          add_le_add hsum (hbackground i hbase)
        _ ≤ K * (B * (1 + K) ^ (m - i.val - 1)) + B * (1 + K) ^ (m - i.val - 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (hrow i hbase) hpower) hBpower
        _ = B * (1 + K) ^ (m - i.val) := by
          have hdepth : m - i.val = (m - i.val - 1) + 1 := by have := i.isLt; omega
          conv_rhs => rw [hdepth, pow_succ]
          ring
  exact fun i hi => h _ i rfl hi

/-- The fixed total absolute coefficient mass. -/
private def probeCoefficientMass {m k : ℕ} (F : FlagSignature m k) : ℝ :=
  ∑ r, ∑ l, |F.coefficient r l|

/-- A fixed finite polynomial in exp(f+1), with one extra scale factor,
has a multiplier whose logarithm is bounded by a fixed multiple of f. -/
private theorem probe_triangular_multiplier {S f : ℝ} (q : ℕ) (hS : 0 ≤ S) (hf : 1 ≤ f) :
    Real.exp (f + 1) * (1 + S * Real.exp (f + 1)) ^ q ≤
      Real.exp (((q + 1 : ℕ) : ℝ) * (Real.log (1 + S) + 2) * f) := by
  let Z := Real.exp (f + 1)
  let X := (1 + S) * Z
  have hZ : 1 ≤ Z := Real.one_le_exp (by linarith)
  have hZX : Z ≤ X := by dsimp only [X]; nlinarith
  have hRX : 1 + S * Z ≤ X := by dsimp only [X]; nlinarith
  have hX : X = Real.exp (Real.log (1 + S) + (f + 1)) := by
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have hlog := Real.log_nonneg (show 1 ≤ 1 + S by linarith)
  calc
    _ ≤ X * X ^ q := mul_le_mul hZX
      (pow_le_pow_left₀ (by positivity) hRX q) (pow_nonneg (by positivity) _) (by positivity)
    _ = X ^ (q + 1) := by rw [pow_succ]; ring
    _ = Real.exp (((q + 1 : ℕ) : ℝ) * (Real.log (1 + S) + (f + 1))) := by
      rw [hX, Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr
      (by have hinner : Real.log (1 + S) + (f + 1) ≤ (Real.log (1 + S) + 2) * f := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg (q + 1))])

/-- Two current determinations have identical free logarithms. Their
background differences therefore control every retained logarithm by a
finite polynomial in the common exponential bound. -/
private theorem probe_band_difference_polynomial {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign sign' : Bool} {j j' base : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) (hz' : z ∈ (geometry.room sign' j').domain)
    {L B : ℝ} (hB : 0 ≤ B)
    (hleft : ∀ l, base < l → ((geometry.determination sign j).logarithm l z).re ≤ L)
    (hright : ∀ l, base < l → ((geometry.determination sign' j').logarithm l z).re ≤ L)
    (hbackground : ∀ l, base ≤ l → ‖(geometry.determination sign j).background z l -
      (geometry.determination sign' j').background z l‖ ≤ B)
    (r : Fin m) (hbase : base ≤ r) :
    ‖(geometry.determination sign j).logarithm r z -
      (geometry.determination sign' j').logarithm r z‖ ≤
        B * (1 + probeCoefficientMass F * Real.exp L) ^ (m - r.val) := by
  let V := geometry.determination sign j
  let W := geometry.determination sign' j'
  let a : Fin m → Fin m → ℝ := fun i l => |F.coefficient i l| * Real.exp L
  let d : Fin m → ℝ := fun i => ‖V.logarithm i z - W.logarithm i z‖
  let b : Fin m → ℝ := fun i => ‖V.background z i - W.background z i‖
  have hmass : 0 ≤ probeCoefficientMass F :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hrow (i : Fin m) (_hbi : base ≤ i) : (∑ l, a i l) ≤ probeCoefficientMass F * Real.exp L := by
    have hcoeff : (∑ l, |F.coefficient i l|) ≤ probeCoefficientMass F :=
      Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun l _ => abs_nonneg (F.coefficient s l))
        (Finset.mem_univ i)
    change (∑ l, |F.coefficient i l| * Real.exp L) ≤ _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos L).le
  have hrec (i : Fin m) (hbi : base ≤ i) : d i ≤ (∑ l, a i l * d l) + b i := by
    by_cases hfree : i ∈ Set.range F.freeNode
    · obtain ⟨t, rfl⟩ := hfree
      have heq : V.logarithm (F.freeNode t) z = W.logarithm (F.freeNode t) z :=
        (V.free_identity z (geometry.domain_inside sign j hz) t).trans
          (W.free_identity z (geometry.domain_inside sign' j' hz') t).symm
      change ‖V.logarithm (F.freeNode t) z - W.logarithm (F.freeNode t) z‖ ≤ _
      rw [heq, sub_self, norm_zero]
      exact add_nonneg (Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos L).le) (norm_nonneg _)) (norm_nonneg _)
    · have heq : V.logarithm i z - W.logarithm i z =
          (∑ l, (F.coefficient i l : ℂ) *
            (Complex.exp (V.logarithm l z) - Complex.exp (W.logarithm l z))) +
              (V.background z i - W.background z i) := by
        rw [V.dependency_identity z (geometry.domain_inside sign j hz) i hfree,
          W.dependency_identity z (geometry.domain_inside sign' j' hz') i hfree]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      have hterm (l : Fin m) :
          ‖(F.coefficient i l : ℂ) * (Complex.exp (V.logarithm l z) -
            Complex.exp (W.logarithm l z))‖ ≤ a i l * d l := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        by_cases hil : i < l
        · have hdiff := probe_exp_difference (hleft l (hbi.trans_lt hil))
            (hright l (hbi.trans_lt hil))
          exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans_eq (by dsimp only [a, d]; ring)
        · simp only [F.triangular i l (le_of_not_gt hil), abs_zero, zero_mul, a, le_refl]
      change ‖V.logarithm i z - W.logarithm i z‖ ≤ _
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm l)) le_rfl)
  exact probe_triangular_recurrence a d b base
    (fun i l => mul_nonneg (abs_nonneg _) (Real.exp_pos L).le)
    (fun i l hli => by simp only [a, F.triangular i l hli, abs_zero, zero_mul])
    (mul_nonneg hmass (Real.exp_pos L).le) hB hrow hbackground hrec r hbase

/-- One coefficient-dependent exponential multiplier controls current
logarithm and retained scale differences, including the preceding logarithm. -/
theorem probe_band_difference_multiplier {m k : ℕ} (F : FlagSignature m k) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : FreePath F) (geometry : AngularGeometry P)
      (sign sign' : Bool) (j j' p base r : Fin m) (z : ℂ) (B : ℝ),
      z ∈ (geometry.room sign j).domain → z ∈ (geometry.room sign' j').domain →
      j ≤ p → j' ≤ p → p.val ≤ base.val + 1 → base ≤ r →
      Antitone (fun t => P.referenceLog t z.re) → geometry.error.value z.re ≤ 1 → 0 ≤ B →
      (∀ l, base ≤ l → ‖(geometry.determination sign j).background z l -
        (geometry.determination sign' j').background z l‖ ≤ B) →
      ‖(geometry.determination sign j).logarithm r z -
        (geometry.determination sign' j').logarithm r z‖ ≤ Real.exp (D * P.referenceLog p z.re) * B ∧
      (p ≤ r → ‖(geometry.determination sign j).scale r z -
        (geometry.determination sign' j').scale r z‖ ≤ Real.exp (D * P.referenceLog p z.re) * B) := by
  let S := probeCoefficientMass F
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  let D := ((m + 1 : ℕ) : ℝ) * (Real.log (1 + S) + 2)
  have hD : 0 < D := mul_pos (by positivity) (by linarith [Real.log_nonneg (show 1 ≤ 1 + S by linarith)])
  refine ⟨D, hD, ?_⟩
  intro P geometry sign sign' j j' p base r z B hz hz' hjp hj'p hpbase hbr horder herr hB hbackground
  let f := P.referenceLog p z.re
  let Z := Real.exp (f + 1)
  have hf : 1 ≤ f := (geometry.reference_positive sign j p z.re hz.1).le
  have hZ : 1 ≤ Z := Real.one_le_exp (by linarith)
  have hreal (s : Bool) (a : Fin m) (ha : z ∈ (geometry.room s a).domain)
      (hap : a ≤ p) (l : Fin m) (hpl : p ≤ l) :
      ((geometry.determination s a).logarithm l z).re ≤ f + 1 := by
    have h := (abs_le.mp (geometry.angular_real s a l z (hap.trans hpl) ha)).2
    have hord := horder hpl
    dsimp only [f]
    linarith
  have hpl (l : Fin m) (hbl : base < l) : p ≤ l := by
    change base.val < l.val at hbl
    change p.val ≤ l.val
    omega
  have hpoly := probe_band_difference_polynomial geometry hz hz' hB
    (fun l hl => hreal sign j hz hjp l (hpl l hl))
    (fun l hl => hreal sign' j' hz' hj'p l (hpl l hl)) hbackground r hbr
  have hR : 1 ≤ 1 + S * Z := by nlinarith [mul_nonneg hS (zero_le_one.trans hZ)]
  have hpow : (1 + S * Z) ^ (m - r.val) ≤ (1 + S * Z) ^ m :=
    pow_le_pow_right₀ hR (Nat.sub_le _ _)
  have hpoly' : ‖(geometry.determination sign j).logarithm r z -
      (geometry.determination sign' j').logarithm r z‖ ≤ B * (1 + S * Z) ^ m :=
    hpoly.trans (mul_le_mul_of_nonneg_left hpow hB)
  have hmult : Z * (1 + S * Z) ^ m ≤ Real.exp (D * f) := probe_triangular_multiplier m hS hf
  constructor
  · have hfirst : (1 + S * Z) ^ m ≤ Z * (1 + S * Z) ^ m := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hZ (pow_nonneg (by linarith) m)
    exact hpoly'.trans ((mul_le_mul_of_nonneg_left (hfirst.trans hmult) hB).trans_eq (mul_comm _ _))
  · intro hpr
    have hscale := probe_exp_difference (hreal sign j hz hjp r hpr)
      (hreal sign' j' hz' hj'p r hpr)
    change ‖Complex.exp _ - Complex.exp _‖ ≤ _
    calc
      _ ≤ Z * ‖(geometry.determination sign j).logarithm r z -
          (geometry.determination sign' j').logarithm r z‖ := hscale
      _ ≤ Z * (B * (1 + S * Z) ^ m) := mul_le_mul_of_nonneg_left hpoly' (Real.exp_pos _).le
      _ = B * (Z * (1 + S * Z) ^ m) := by ring
      _ ≤ B * Real.exp (D * f) := mul_le_mul_of_nonneg_left hmult hB
      _ = _ := mul_comm _ _


end Hilbert16.PackageProofs.FirstLeafProbeFamilies
