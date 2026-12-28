import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinableReducedWritings
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableRescaling
import Hilbert16.ScalarSubdivision.RationalClockCoefficientDefinability
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RescaledRational
import Hilbert16.ScalarSubdivision.ResonantWeighting
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Rational scalar data of a weighted piece

Rational weighting `U = u / τ^α` changes only the base coefficients of a
rational scalar field: the weighted numerator is `N(sU) − sαU·D(sU)` and the
weighted denominator `s·D(sU)` with `s = τ^α`, and their coefficients remain
definable where the old ones are and the clock is positive.
Source: 09-subdivision.tex:600–624.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

/-- A function definable on a definable set and another definable on its
complement glue to a function definable everywhere. -/
theorem globallySubanalyticOn_ite_on {n : ℕ} {T : Set (Space n)} (hT : GloballySubanalytic T)
    {f g : Space n → ℝ} (hf : GloballySubanalyticOn T f) (hg : GloballySubanalyticOn Tᶜ g)
    [DecidablePred (· ∈ T)] :
    GloballySubanalyticOn univ (fun x => if x ∈ T then f x else g x) := by
  unfold GloballySubanalyticOn at hf hg ⊢
  convert hf.union hg using 1
  ext z
  simp only [mem_ofPred_eq, mem_univ, true_and, mem_union, mem_compl_iff]
  by_cases hz : Fin.init z ∈ T <;> simp [hz]

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The scale of the weighted state at a base point. -/
def weightScale (α : ℚ) (v : Space (a + 1)) : ℝ := Real.rpow (v (Fin.last a)) (α : ℝ)

/-- Rational data of the weighted piece. Source: 09-subdivision.tex:600–616. -/
def _root_.Hilbert16.ScalarSubdivision.RationalScalarData.weight (R : RationalScalarData P M q) (α : ℚ) :
    RationalScalarData (weightedScalarPiece P α) (max M (q + 1)) q where
  numerator v := rescaledNumerator (R.numerator v) (R.denominator v) (weightScale α v) α
  denominator v := rescaledDenominator (R.denominator v) (weightScale α v)
  numerator_degree v := (natDegree_rescaledNumerator_le _ _ _ _).trans
    (max_le_max (R.numerator_degree v) (Nat.add_le_add_right (R.denominator_degree v) 1))
  denominator_degree v := (natDegree_rescaledDenominator_le _ _).trans (R.denominator_degree v)
  denominator_nonzero x hx := by
    have hτ : 0 < (P.coordinate x).1 := P.positive_clock x hx
    have hs : 0 < Real.rpow (P.coordinate x).1 (α : ℝ) := Real.rpow_pos_of_pos hτ _
    have hD := R.denominator_nonzero x hx
    have hbase : clockBasePoint (weightedScalarPiece P α) x = clockBasePoint P x := by
      simp only [clockBasePoint_eq, weightedScalarPiece_coordinate]
    rw [hbase]
    simp only [rescaledDenominator, Polynomial.eval_mul, Polynomial.eval_C,
      eval_translatedPolynomial, zero_add, weightedScalarPiece_coordinate]
    have hlast : (clockBasePoint P x) (Fin.last a) = (P.coordinate x).1 := by
      simp [clockBasePoint_eq]
    simp only [weightScale, hlast]
    refine mul_ne_zero hs.ne' ?_
    rw [mul_div_cancel₀ _ hs.ne']
    exact hD
  actual x hx := by
    have hτ : 0 < (P.coordinate x).1 := P.positive_clock x hx
    have hs : 0 < Real.rpow (P.coordinate x).1 (α : ℝ) := Real.rpow_pos_of_pos hτ _
    have hD := R.denominator_nonzero x hx
    have hbase : clockBasePoint (weightedScalarPiece P α) x = clockBasePoint P x := by
      simp only [clockBasePoint_eq, weightedScalarPiece_coordinate]
    have hlast : (clockBasePoint P x) (Fin.last a) = (P.coordinate x).1 := by
      simp [clockBasePoint_eq]
    rw [hbase]
    simp only [weightScale, hlast]
    rw [weightedScalarPiece_coordinate]
    dsimp only
    rw [weightedScalarPiece_scalar P α _ hτ]
    set s := Real.rpow (P.coordinate x).1 (α : ℝ)
    have hsU : s * ((P.coordinate x).2 / s) = (P.coordinate x).2 := mul_div_cancel₀ _ hs.ne'
    rw [← rescaledRational_identity _ _ s (α : ℝ) _ hs.ne' (by rw [hsU]; exact hD), hsU]
    congr 2
    rw [R.actual x hx]

/-- The weighted data are definable where the old data are and the clock is
positive. Source: 09-subdivision.tex:617–624. -/
theorem _root_.Hilbert16.ScalarSubdivision.RationalScalarData.weight_definable (R : RationalScalarData P M q) (α : ℚ)
    {B : Set (Space (a + 1))} (hB : GloballySubanalytic B) (hR : R.DefinableOn B)
    (hpos : ∀ v ∈ B, 0 < v (Fin.last a)) :
    (R.weight α).DefinableOn B := by
  have ht : GloballySubanalyticOn B (fun v => v (Fin.last a)) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X (Fin.last a))
  have hs : GloballySubanalyticOn B (weightScale α) :=
    globallySubanalyticOn_rpow_rat ht (fun v hv => (hpos v hv).le) α
  exact ⟨DefinablePolynomialFamily.rescaledNumerator hB hR.1 hR.2 M q
      (fun v _ => R.numerator_degree v) (fun v _ => R.denominator_degree v) hs α,
    DefinablePolynomialFamily.rescaledDenominator hB hR.2 q (fun v _ => R.denominator_degree v) hs⟩

end Hilbert16.ResonantRedo
