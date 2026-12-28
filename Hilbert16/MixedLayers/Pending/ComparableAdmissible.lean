import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ClusterEstimate
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ComparableJetAnalytic
import Hilbert16.MixedLayers.Pending.ComparableJetSummable
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.Pending.FlagBackgroundGerm
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-!
# Admissibility of the comparable cluster recipe
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers


/-- The derivative piece `p % 11` shifts a monomial only in its clock and detuning powers, never in its slope. -/
private theorem comparable_monomialShift_slope (μ : MixedMonomial) (j : ℕ) :
    (mixedMonomialShift μ j).slope = μ.slope := by
  unfold mixedMonomialShift
  split <;> rfl

/-- The constant flag array of the zero function is zero. -/
private theorem comparable_flagConstant_zero {m n : ℕ} {b : Space n} :
    flagConstant m (b := b) (fun _ => (0 : ℂ)) = 0 := by
  rw [flagConstant, ordinaryGermAt, dif_pos analyticAt_const]
  have hz : (ComplexOrdinaryGerm.ofFun (fun _ : Space n => (0 : ℂ))
      (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b) :
      ComplexOrdinaryGerm b) = 0 := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  rw [hz, map_zero]

/-- Every term of the comparable complex recipe has detuning slope zero. -/
private theorem comparable_complexRecipe_slope (S : MixedSpec) [Countable (OrderedMixedTree S)] (c₀ : ℝ)
    (p : ℕ) : ((mixedComparableComplexRecipe S c₀).monomial p).slope = 0 := by
  have key : ∀ i : MixedComparableIndex S c₀, (mixedComparableMonomial c₀ i).slope = 0 := by
    rintro (_ | ⟨ν, a, q⟩) <;> rfl
  simp only [mixedComparableComplexRecipe]
  split_ifs <;> exact key _

/-- Every ambient derivative of the comparable complex recipe keeps detuning slope zero. -/
private theorem comparable_complexJet_slope {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (C : MixedCertificate K S) (c₀ : ℝ) (word : List (Fin a)) (p : ℕ) :
    ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).slope = 0 := by
  induction word generalizing p with
  | nil => exact comparable_complexRecipe_slope S c₀ p
  | cons j rest ih =>
      simp only [MixedComplexRecipe.jet, MixedComplexRecipe.derivative, comparable_monomialShift_slope]
      exact ih (p / 11)

/-- The detuning inverses of the restricted comparable jet are units once the primary second clock is a unit:
every term has slope zero, so each detuning is the formal second clock itself. Source: `08-mixed.tex:1138–1152`. -/
private theorem comparable_complex_detuning_unit {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (C : MixedCertificate K S)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ) (word : List (Fin a)) :
    ∀ sign p, (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C).monomial sign p).inverseDetuningPower ≠ 0 →
      IsUnit (formalDetuning A (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C).monomial sign p).slope) := by
  intro sign p _
  have hs : (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C).monomial sign p).slope = 0 :=
    comparable_complexJet_slope C c₀ word p
  rw [hs]
  have hzero : formalDetuning A 0 = formalClock D (A.clockExpression 1) := by
    simp [formalDetuning, comparable_flagConstant_zero]
  have hprimary : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  have hW : ∃ r, A.clockExpression 1 = .primary r := by
    cases h : A.clockExpression 1 with
    | primary r => exact ⟨r, rfl⟩
    | ordinary value => simp [h, ClockExpression.IsPrimary] at hprimary
  obtain ⟨r, hr⟩ := hW
  rw [hzero, hr]
  simpa [hr] using (primary_formalClock_unit A 1 hr).1

/-- The cluster recipe and its ambient derivatives are admissible along every comparable proportional substitution. -/
theorem mixedComparableRecipe_admissible {S : MixedSpec} (G : MixedTreeCoefficients S) {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D)
    (hratio : clockCoefficient (A.clockExpression 1) = c₀ • clockCoefficient (A.clockExpression 0)) :
    MixedRecipeAdmissible ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) A := by
  exact ⟨fun sign => comparable_jet_summable G C (mixedTreeSize_compatible_bounds hC) word c₀ hc₀ hrates hfast A sign,
    fun sign p => comparable_jet_analytic G C hC word c₀ hc₀ hrates hfast A sign p,
    comparable_complex_detuning_unit C A c₀ word⟩

end Hilbert16.MixedLayers
