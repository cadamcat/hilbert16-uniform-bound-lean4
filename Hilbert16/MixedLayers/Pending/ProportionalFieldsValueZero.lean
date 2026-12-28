import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeadChild
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedComparableChart

variable (X : MixedComparableChart G c₀ word A)

/- Proof sketch. `mixedRecipeChargeValue … ν`: every term with nonzero coefficient of the jet recipe has charge
`rate₀ + c₀ rate₁` a tree charge, `0` or `c₀` (`mixedComparableComplexRecipe`: monomial rates `(ν, 0)` with `ν` a tree charge
for the cluster terms and `(0, damped)` for the free term; `MixedComplexRecipe.derivative` keeps the rates), so for `ν` outside
the charge set every summand is `0` (filter fails or coefficient zero: induction on the word). -/
private lemma mixedMonomialShift_rate (μ : MixedMonomial) (k : ℕ) (i : Fin 2) :
    (mixedMonomialShift μ k).rate i = μ.rate i := by
  simp only [mixedMonomialShift]
  split <;> rfl

private theorem mixedRecipeJet_rate_mem (R : MixedComplexRecipe S) (c₀ : ℝ)
    (word : List (Fin a))
    (hR : ∀ p, (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 ∈ mixedMainChargeSet S c₀) :
    ∀ p, ((MixedComplexRecipe.jet C word R).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word R).monomial p).rate 1 ∈ mixedMainChargeSet S c₀ := by
  induction word with
  | nil =>
      intro p
      exact hR p
  | cons j rest ih =>
      intro p
      simpa only [MixedComplexRecipe.jet, MixedComplexRecipe.derivative,
        mixedMonomialShift_rate] using ih (p / 11)

private theorem mixedComparableComplexRecipe_rate_mem (c₀ : ℝ) [Countable (OrderedMixedTree S)]
    (p : ℕ) :
    ((mixedComparableComplexRecipe S c₀).monomial p).rate 0 +
      c₀ * ((mixedComparableComplexRecipe S c₀).monomial p).rate 1 ∈ mixedMainChargeSet S c₀ := by
  classical
  unfold mixedComparableComplexRecipe
  dsimp
  by_cases h : ∃ i, mixedComparableNumbering S c₀ i = p
  · simp only [dif_pos h]
    cases h.choose with
    | none =>
        cases hd : S.damped <;> simp [mixedComparableMonomial, mixedMainChargeSet, hd]
    | some i =>
        rcases i with ⟨ν, a, q⟩
        simp [mixedComparableMonomial, mixedMainChargeSet, ν.property]
  · simp only [dif_neg h]
    cases hd : S.damped <;> simp [mixedComparableMonomial, mixedMainChargeSet, hd]

theorem value_zero : ∀ ν (hν : 0 ≤ ν), ν ∉ mixedMainChargeSet S c₀ → (X.baseRooms.presentation ν hν).value = 0 := by
  intro ν hν hνnot
  funext y
  change mixedRecipeChargeValue X.baseData
      (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν
      (X.baseRooms.size ν) y = 0
  unfold mixedRecipeChargeValue
  calc
    _ = ∑' p : ℕ, (0 : ℂ) := tsum_congr fun p => by
      have hrate := mixedRecipeJet_rate_mem
        (C := C) (R := mixedComparableComplexRecipe S c₀) (c₀ := c₀) (word := word)
        (mixedComparableComplexRecipe_rate_mem (S := S) c₀) p
      have hfilter : ¬ (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
          c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 = ν ∧
          ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 1 = 0 ∧
          ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 1 = 0 ∧
          ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).detuningPower = 0 ∧
          ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inverseDetuningPower = 0) := by
        rintro ⟨hcharge, -, -, -, -⟩
        apply hνnot
        rw [← hcharge]
        exact hrate
      simp [hfilter]
    _ = 0 := tsum_zero

end MixedComparableChart

end Hilbert16.MixedLayers
