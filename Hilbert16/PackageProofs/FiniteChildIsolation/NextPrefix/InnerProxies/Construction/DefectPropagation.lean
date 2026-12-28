import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Defect Propagation

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- A nonnegative triangular recurrence on a retained suffix has a finite
power bound, with only its row sum and background bound as parameters. -/
theorem triangular_recurrence_bound {m : ℕ} (a : Fin m → Fin m → ℝ)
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

end

section

/-- The fixed total absolute coefficient mass. -/
noncomputable def flagCoefficientNormSum {m k : ℕ} (F : FlagSignature m k) : ℝ :=
  ∑ r, ∑ l, |F.coefficient r l|

end

section

/-- A fixed finite polynomial in exp(f+1), with one extra scale factor,
has a multiplier whose logarithm is bounded by a fixed multiple of f. -/
theorem triangular_multiplier_le_exp {S f : ℝ} (q : ℕ) (hS : 0 ≤ S) (hf : 1 ≤ f) :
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

end

section

/-- The sum of actual current-background defects in a retained suffix. -/
noncomputable def backgroundDefectMass {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) (j base : Fin m) (z : ℂ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (base ≤ ·),
    ‖pathDefect (fun w => (geometry.determination sign j).background w r) z‖

end

section

/-- Exact triangular defect identities give a quantitative suffix estimate
with a finite power of the actual retained scale bound. -/
theorem band_logarithm_defect_le_polynomial {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j base : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) {Z : ℝ} (hZ : 0 ≤ Z)
    (hscale : ∀ l, base < l → ‖(geometry.determination sign j).scale l z‖ ≤ Z)
    (r : Fin m) (hbase : base ≤ r) :
    ‖pathDefect ((geometry.determination sign j).logarithm r) z‖ ≤
      backgroundDefectMass geometry sign j base z *
        (1 + flagCoefficientNormSum F * Z) ^ (m - r.val) := by
  classical
  let D := geometry.determination sign j
  let a : Fin m → Fin m → ℝ := fun i l => |F.coefficient i l| * ‖D.scale l z‖
  have hmass : 0 ≤ flagCoefficientNormSum F :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hB : 0 ≤ backgroundDefectMass geometry sign j base z :=
    Finset.sum_nonneg fun l _ => norm_nonneg _
  have hrow (i : Fin m) (hbi : base ≤ i) : (∑ l, a i l) ≤ flagCoefficientNormSum F * Z := by
    have hsum : (∑ l, a i l) ≤ (∑ l, |F.coefficient i l|) * Z := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro l _
      by_cases hil : i < l
      · exact mul_le_mul_of_nonneg_left (hscale l (hbi.trans_lt hil)) (abs_nonneg _)
      · simp only [a, F.triangular i l (le_of_not_gt hil), abs_zero, zero_mul, le_refl]
    have hcoeff : (∑ l, |F.coefficient i l|) ≤ flagCoefficientNormSum F :=
      Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun l _ => abs_nonneg (F.coefficient s l))
        (Finset.mem_univ i)
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff hZ)
  have hbackground (i : Fin m) (hbi : base ≤ i) :
      ‖pathDefect (fun w => D.background w i) z‖ ≤ backgroundDefectMass geometry sign j base z :=
    Finset.single_le_sum (fun l _ => norm_nonneg (pathDefect (fun w => D.background w l) z))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩)
  have hrec (i : Fin m) (_hbi : base ≤ i) :
      ‖pathDefect (D.logarithm i) z‖ ≤
        (∑ l, a i l * ‖pathDefect (D.logarithm l) z‖) +
          ‖pathDefect (fun w => D.background w i) z‖ := by
    by_cases hfree : i ∈ Set.range F.freeNode
    · obtain ⟨free, rfl⟩ := hfree
      rw [band_free_logarithm_defect geometry hz free, norm_zero]
      apply add_nonneg
      · apply Finset.sum_nonneg
        intro l _
        exact mul_nonneg (mul_nonneg (abs_nonneg (F.coefficient (F.freeNode free) l))
          (norm_nonneg (D.scale l z))) (norm_nonneg (pathDefect (D.logarithm l) z))
      · exact norm_nonneg _
    · rw [band_dependent_logarithm_defect geometry hz hfree]
      calc
        _ ≤ ‖∑ l, (F.coefficient i l : ℂ) * D.scale l z * pathDefect (D.logarithm l) z‖ +
            ‖pathDefect (fun w => D.background w i) z‖ := norm_add_le _ _
        _ ≤ (∑ l, ‖(F.coefficient i l : ℂ) * D.scale l z * pathDefect (D.logarithm l) z‖) +
            ‖pathDefect (fun w => D.background w i) z‖ :=
          add_le_add (norm_sum_le Finset.univ (fun l : Fin m =>
            (F.coefficient i l : ℂ) * D.scale l z * pathDefect (D.logarithm l) z)) le_rfl
        _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, a]
  exact triangular_recurrence_bound a
    (fun i => ‖pathDefect (D.logarithm i) z‖) (fun i => ‖pathDefect (fun w => D.background w i) z‖)
    base (fun i l => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (fun i l hli => by simp only [a, F.triangular i l hli, abs_zero, zero_mul])
    (mul_nonneg hmass hZ) hB hrow hbackground hrec r hbase

end

section

/-- On an ordered reference ray, every retained current scale has one common
exponential norm bound with the angular error included. -/
theorem band_scale_norm_le_exp {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j p l : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) (hjp : j ≤ p) (hpl : p ≤ l)
    (horder : Antitone (fun t => P.referenceLog t z.re)) (herr : geometry.error.value z.re ≤ 1) :
    ‖(geometry.determination sign j).scale l z‖ ≤ Real.exp (P.referenceLog p z.re + 1) := by
  rw [BandDetermination.scale, Complex.norm_exp]
  have hreal := (abs_le.mp (geometry.angular_real sign j l z (hjp.trans hpl) hz)).2
  exact Real.exp_le_exp.mpr (by linarith [horder hpl])

end

section

/-- One coefficient-dependent constant controls all retained logarithm and
scale defects, including a suffix starting at the preceding logarithm. -/
theorem exists_band_defect_multiplier {m k : ℕ} (F : FlagSignature m k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : FreePath F) (geometry : AngularGeometry P)
      (sign : Bool) (j p base r : Fin m) (z : ℂ),
      z ∈ (geometry.room sign j).domain → j ≤ p → p.val ≤ base.val + 1 → base ≤ r →
      Antitone (fun t => P.referenceLog t z.re) → geometry.error.value z.re ≤ 1 →
      ‖pathDefect ((geometry.determination sign j).logarithm r) z‖ ≤
        Real.exp (C * P.referenceLog p z.re) * backgroundDefectMass geometry sign j base z ∧
      (p ≤ r → ‖pathDefect ((geometry.determination sign j).scale r) z‖ ≤
        Real.exp (C * P.referenceLog p z.re) * backgroundDefectMass geometry sign j base z) := by
  let S := flagCoefficientNormSum F
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  let C := ((m + 1 : ℕ) : ℝ) * (Real.log (1 + S) + 2)
  have hC : 0 < C := mul_pos (by positivity) (by linarith [Real.log_nonneg (show 1 ≤ 1 + S by linarith)])
  refine ⟨C, hC, ?_⟩
  intro P geometry sign j p base r z hz hjp hpbase hbr horder herr
  let f := P.referenceLog p z.re
  let Z := Real.exp (f + 1)
  let B := backgroundDefectMass geometry sign j base z
  have hf : 1 ≤ f := (geometry.reference_positive sign j p z.re hz.1).le
  have hZ : 1 ≤ Z := Real.one_le_exp (by linarith)
  have hB : 0 ≤ B := Finset.sum_nonneg fun l _ => norm_nonneg _
  have hscales (l : Fin m) (hbl : base < l) : ‖(geometry.determination sign j).scale l z‖ ≤ Z := by
    have hpl : p ≤ l := by change base.val < l.val at hbl; change p.val ≤ l.val; omega
    exact band_scale_norm_le_exp geometry hz hjp hpl horder herr
  have hpoly := band_logarithm_defect_le_polynomial geometry hz (zero_le_one.trans hZ) hscales r hbr
  have hR : 1 ≤ 1 + S * Z := by have := mul_nonneg hS (zero_le_one.trans hZ); linarith
  have hpow : (1 + S * Z) ^ (m - r.val) ≤ (1 + S * Z) ^ m :=
    pow_le_pow_right₀ hR (Nat.sub_le _ _)
  have hmult : Z * (1 + S * Z) ^ m ≤ Real.exp (C * f) := triangular_multiplier_le_exp m hS hf
  have hpoly' : ‖pathDefect ((geometry.determination sign j).logarithm r) z‖ ≤
      B * (1 + S * Z) ^ m := hpoly.trans (mul_le_mul_of_nonneg_left hpow hB)
  constructor
  · have hscale : (1 + S * Z) ^ m ≤ Z * (1 + S * Z) ^ m := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hZ (pow_nonneg (by linarith) m)
    calc
      _ ≤ B * (1 + S * Z) ^ m := hpoly'
      _ ≤ B * Real.exp (C * f) := mul_le_mul_of_nonneg_left (hscale.trans hmult) hB
      _ = _ := mul_comm _ _
  · intro hpr
    rw [band_scale_defect geometry hz r, norm_mul]
    have hnorm := band_scale_norm_le_exp geometry hz hjp hpr horder herr
    calc
      _ ≤ Z * (B * (1 + S * Z) ^ m) :=
        mul_le_mul hnorm hpoly' (norm_nonneg _) (zero_le_one.trans hZ)
      _ = B * (Z * (1 + S * Z) ^ m) := by ring
      _ ≤ B * Real.exp (C * f) := mul_le_mul_of_nonneg_left hmult hB
      _ = _ := mul_comm _ _

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
