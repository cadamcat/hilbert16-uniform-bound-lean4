import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Private
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Regime
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private abbrev Grade := @(existing% Hilbert16.MixedLayers.mlbGrade from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev grade_mul := @(existing% Hilbert16.MixedLayers.mlbGrade_mul from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev grade_const := @(existing% Hilbert16.MixedLayers.mlbGrade_const from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev grade_clock := @(existing% Hilbert16.MixedLayers.mlbGrade_formalClock from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev grade_decay := @(existing% Hilbert16.MixedLayers.mlbGrade_formalDecayRate from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev grade_inverse := @(existing% Hilbert16.MixedLayers.mlbGrade_inverse from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev grade_pow := @(existing% Hilbert16.MixedLayers.mlbGrade_pow from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev main_charge_nonneg := @(existing% Hilbert16.MixedLayers.mlb_main_charge_nonneg from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev shift_rate := @(existing% Hilbert16.MixedLayers.mlb_shift_rate from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

private theorem grade_sub {i : Fin m} {r : ℝ} {x y : FlagArray m n b}
    (hx : Grade i r x) (hy : Grade i r y) : Grade i r (x - y) := by
  intro e he
  have hne : x.coeff e - y.coeff e ≠ 0 := by
    exact he
  by_cases hxe : x.coeff e = 0
  · have hye : y.coeff e ≠ 0 := by
      intro hye
      simp [hxe, hye] at hne
    exact hy e hye
  · exact hx e hxe

theorem monomial_charge (X : MixedSeparatedChart G c₀ word A) (μ : MixedMonomial)
    (e : Hilbert16.Retest.FlagExponent m) (he : (mixedMonomialArray A μ).coeff e ≠ 0) :
    exponentCoordinates m e (mixedLeadNode A) =
      (μ.rate 0 + c₀ * μ.rate 1) * mixedLeadCoeff A := by
  have hL := grade_clock (A.clockExpression 0) (mixedLeadNode A) (X.clock_lead 0)
  have hW := grade_clock (A.clockExpression 1) (mixedLeadNode A) (X.clock_lead 1)
  have hH : Grade (mixedLeadNode A) 0 (formalDetuning A μ.slope) := by
    unfold formalDetuning
    have hm := grade_mul (grade_const (b := b) (mixedLeadNode A) (fun _ => (μ.slope : ℂ))) hL
    exact grade_sub hW (by simpa only [zero_add] using hm)
  have hcp := grade_mul (grade_pow hL (μ.clockPower 0)) (grade_pow hW (μ.clockPower 1))
  have hip := grade_mul (grade_pow (grade_inverse hL) (μ.inversePower 0))
    (grade_pow (grade_inverse hW) (μ.inversePower 1))
  have hhp := grade_mul (grade_pow hH μ.detuningPower) (grade_pow (grade_inverse hH) μ.inverseDetuningPower)
  have hg := grade_mul (grade_mul (grade_mul
    (grade_mul (grade_decay (A.clockExpression 0) (μ.rate 0) (mixedLeadNode A))
      (grade_decay (A.clockExpression 1) (μ.rate 1) (mixedLeadNode A))) hcp) hip) hhp
  simp only [zero_add, add_zero] at hg
  have hc := hg e he
  rw [first_leading X, second_leading X] at hc
  convert hc using 1 <;> ring

theorem term_coeff_zero_of_charge (X : MixedSeparatedChart G c₀ word A)
    (R : MixedTerminalRecipe a) (sign : Bool) (p : ℕ) (e : Space m)
    (hq : (R.monomial sign p).rate 0 + c₀ * (R.monomial sign p).rate 1 ≠ mixedLeadCharge A e) :
    (mixedTerm R A sign p).coeff (exponentOfCoordinates m e) = 0 := by
  have hm : Grade (mixedLeadNode A)
      (((R.monomial sign p).rate 0 + c₀ * (R.monomial sign p).rate 1) * mixedLeadCoeff A)
      (mixedMonomialArray A (R.monomial sign p)) := monomial_charge X _
  have hg := grade_mul (grade_const (b := b) (mixedLeadNode A) (mixedTermFunction R A sign p)) hm
  simp only [zero_add] at hg
  by_contra hne
  have hc := hg (exponentOfCoordinates m e) hne
  rw [exponentCoordinates_ofCoordinates] at hc
  have he : e (mixedLeadNode A) = mixedLeadCharge A e * mixedLeadCoeff A := by
    unfold mixedLeadCharge
    rw [dif_pos (mixedLeadNode A).isLt, div_mul_cancel₀ _ (mixedLeadCoeff_pos A).ne']
  rw [he] at hc
  exact hq (mul_right_cancel₀ (mixedLeadCoeff_pos A).ne' hc).symm

theorem jet_charge_nonneg (X : MixedSeparatedChart G c₀ word A) :
    ∀ p, 0 ≤ ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 1 := by
  have hbase : ∀ idx : MixedSeparatedIndex S c₀,
      0 ≤ (mixedSeparatedMonomial c₀ idx).rate 0 + c₀ * (mixedSeparatedMonomial c₀ idx).rate 1 := by
    intro idx
    rcases idx with _ | ⟨ν, B, l, e⟩
    · by_cases hd : S.damped = true <;> simp [mixedSeparatedMonomial, hd, X.ratio_pos.le]
    · obtain ⟨T, hT⟩ := ν.property
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hT
      have hn : 0 ≤ (ν : ℝ) := hj ▸ main_charge_nonneg T c₀ X.ratio_pos.le (rates_pos X) j
      simpa only [mixedSeparatedMonomial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        sub_add_cancel, mul_comm c₀ (B : ℝ)] using hn
  have hrec : ∀ (w : List (Fin a)) p,
      0 ≤ ((MixedComplexRecipe.jet C w (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 0 +
        c₀ * ((MixedComplexRecipe.jet C w (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 1 := by
    intro w
    induction w with
    | nil =>
      intro p
      change 0 ≤ ((mixedSeparatedComplexRecipe S c₀).monomial p).rate 0 +
        c₀ * ((mixedSeparatedComplexRecipe S c₀).monomial p).rate 1
      unfold mixedSeparatedComplexRecipe
      dsimp only
      split_ifs <;> exact hbase _
    | cons j rest ih =>
      intro p
      change 0 ≤ (mixedMonomialShift ((MixedComplexRecipe.jet C rest
        (mixedSeparatedComplexRecipe S c₀)).monomial (p / 11)) (p % 11)).rate 0 +
        c₀ * (mixedMonomialShift ((MixedComplexRecipe.jet C rest
        (mixedSeparatedComplexRecipe S c₀)).monomial (p / 11)) (p % 11)).rate 1
      rw [shift_rate]
      exact ih (p / 11)
  exact hrec word

theorem terminal_negative (X : MixedSeparatedChart G c₀ word A) (sign : Bool) (e : Space m)
    (hν : ¬ 0 ≤ mixedLeadCharge A e) :
    ((mixedTerminalArray
      (fun _ => (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C) A)
      sign).coeff (exponentOfCoordinates m e) = 0 := by
  have hterm : ∀ p, (mixedTerm
      ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C) A sign p).coeff
        (exponentOfCoordinates m e) = 0 := by
    intro p
    apply term_coeff_zero_of_charge X
    have hp := jet_charge_nonneg X p
    change 0 ≤ _ at hp
    intro heq
    exact hν (heq ▸ hp)
  unfold mixedTerminalArray flagSum arrayOfCoeff
  split_ifs <;> simp [hterm]

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
