import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Base
import Hilbert16.MixedLayers.Pending.SeparatedRecipeSummable
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

theorem leadIndex_eq {c : Space m} {i : Fin m} (hi : c i ≠ 0)
    (hb : ∀ l, l < i → c l = 0) : leadIndex c = (i : WithTop (Fin m)) := by
  classical
  unfold leadIndex
  apply le_antisymm
  · exact Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  · apply Finset.le_min
    intro j hj
    exact WithTop.coe_le_coe.mpr (not_lt.mp fun h => (Finset.mem_filter.mp hj).2 (hb j h))

theorem detuning_index (X : MixedSeparatedChart G c₀ word A) :
    leadIndex (mixedDetuningCoeff A c₀) = (mixedDetuningNode A c₀ : WithTop (Fin m)) := by
  cases h : leadIndex (mixedDetuningCoeff A c₀) with
  | top =>
    have heq : mixedDetuningNode A c₀ = mixedLeadNode A := by
      unfold mixedDetuningNode
      rw [h]
      change Option.elim none (mixedLeadNode A) id = mixedLeadNode A
      rfl
    exact False.elim ((lt_irrefl _ : ¬ mixedLeadNode A < mixedLeadNode A)
      (heq ▸ X.detuning_lead))
  | coe j =>
    unfold mixedDetuningNode
    rw [h]
    rfl

theorem detuning_before (X : MixedSeparatedChart G c₀ word A) (l : Fin m)
    (hl : l < mixedDetuningNode A c₀) : mixedDetuningCoeff A c₀ l = 0 := by
  classical
  by_contra hne
  have hmin : leadIndex (mixedDetuningCoeff A c₀) ≤ (l : WithTop (Fin m)) :=
    Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  rw [detuning_index X] at hmin
  exact (not_le_of_gt hl) (WithTop.coe_le_coe.mp hmin)

theorem first_leading (X : MixedSeparatedChart G c₀ word A) :
    clockCoefficients (A.clockExpression 0) (mixedLeadNode A) = mixedLeadCoeff A := by
  rw [(mixed_first_clock_primary A).choose_spec]
  rfl

theorem second_leading (X : MixedSeparatedChart G c₀ word A) :
    clockCoefficients (A.clockExpression 1) (mixedLeadNode A) = c₀ * mixedLeadCoeff A := by
  have h := detuning_before X _ X.detuning_lead
  change clockCoefficients (A.clockExpression 1) (mixedLeadNode A) -
    c₀ * clockCoefficients (A.clockExpression 0) (mixedLeadNode A) = 0 at h
  rw [first_leading X] at h
  linarith

theorem regime_order (X : MixedSeparatedChart G c₀ word A) : (mixedRegime A).order = .eq := by
  have h0 := leadIndex_eq (c := clockCoefficients (A.clockExpression 0))
    (i := mixedLeadNode A) (by rw [first_leading X]; exact (mixedLeadCoeff_pos A).ne') (X.clock_lead 0)
  have h1 := leadIndex_eq (c := clockCoefficients (A.clockExpression 1))
    (i := mixedLeadNode A) (by rw [second_leading X]; exact (mul_pos X.ratio_pos (mixedLeadCoeff_pos A)).ne')
    (X.clock_lead 1)
  change compare (leadIndex (clockCoefficients (A.clockExpression 0)))
    (leadIndex (clockCoefficients (A.clockExpression 1))) = .eq
  rw [h0, h1]
  simp

theorem regime_ratio (X : MixedSeparatedChart G c₀ word A) : (mixedRegime A).ratio = c₀ := by
  have h0 := leadIndex_eq (c := clockCoefficients (A.clockExpression 0))
    (i := mixedLeadNode A) (by rw [first_leading X]; exact (mixedLeadCoeff_pos A).ne') (X.clock_lead 0)
  have h1 := leadIndex_eq (c := clockCoefficients (A.clockExpression 1))
    (i := mixedLeadNode A) (by rw [second_leading X]; exact (mul_pos X.ratio_pos (mixedLeadCoeff_pos A)).ne')
    (X.clock_lead 1)
  change leadValue (clockCoefficients (A.clockExpression 1)) /
    leadValue (clockCoefficients (A.clockExpression 0)) = c₀
  simp only [leadValue, h0, h1]
  change clockCoefficients (A.clockExpression 1) (mixedLeadNode A) /
    clockCoefficients (A.clockExpression 0) (mixedLeadNode A) = c₀
  rw [first_leading X, second_leading X, mul_div_cancel_right₀ _ (mixedLeadCoeff_pos A).ne']

theorem regime_not_proportional (X : MixedSeparatedChart G c₀ word A) :
    (mixedRegime A).proportional = false := by
  classical
  by_contra hn
  have hp : (mixedRegime A).proportional = true := by simpa using hn
  have h := mixedRegime_proportional hp (A := A) rfl
  rw [regime_ratio X] at h
  have hz : mixedDetuningCoeff A c₀ = 0 := sub_eq_zero.mpr h
  have hi0 : leadIndex (0 : Space m) = ⊤ := by
    unfold leadIndex
    have hempty : (Finset.univ.filter fun j : Fin m => (0 : Space m) j ≠ 0) = ∅ := by
      ext j
      simp
    rw [hempty, Finset.min_empty]
  have hlead : mixedDetuningLeadCoeff A c₀ = 0 := by
    unfold mixedDetuningLeadCoeff
    rw [hz]
    unfold leadValue
    rw [hi0]
    rfl
  exact X.detuning_coeff hlead

theorem rates_pos (X : MixedSeparatedChart G c₀ word A) :
    (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j := by
  simpa only [regime_ratio X] using mixedRegime_rates_pos (regime_order X) (A := A) rfl

theorem fast_rates (X : MixedSeparatedChart G c₀ word A) :
    (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j := by
  simpa only [regime_ratio X] using mixedRegime_fast_rates (regime_order X) (A := A) rfl

theorem family_summable (X : MixedSeparatedChart G c₀ word A) (sign : Bool) :
    FlagFamilySummable
      (mixedTerm ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C) A sign) := by
  simpa only [regime_ratio X] using
    mixedSeparated_recipe_summable C word (mixedRegime A) (regime_order X)
      (regime_not_proportional X) A rfl sign

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
