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
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

private def mixedRecipeChargeSupport (R : MixedComplexRecipe S) (c₀ : ℝ) : Prop :=
  ∀ p, (∀ x oL oW, R.coefficient p x oL oW = 0) ∨
    (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 ∈ mixedMainChargeSet S c₀

private theorem mixedRecipeChargeSupport_derivative {R : MixedComplexRecipe S} {c₀ : ℝ}
    (hR : mixedRecipeChargeSupport R c₀) (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (vL vW : ℝ) :
    mixedRecipeChargeSupport (MixedComplexRecipe.derivative v vL vW R) c₀ := by
  intro p
  have hp := hR (p / 11)
  have hrate :
      ((MixedComplexRecipe.derivative v vL vW R).monomial p).rate 0 +
          c₀ * ((MixedComplexRecipe.derivative v vL vW R).monomial p).rate 1 =
        (R.monomial (p / 11)).rate 0 + c₀ * (R.monomial (p / 11)).rate 1 := by
    have hmod : p % 11 < 11 := Nat.mod_lt _ (by decide)
    interval_cases h : p % 11 <;>
      simp [MixedComplexRecipe.derivative, mixedMonomialShift, h]
  rcases hp with hzero | hcharge
  · left
    intro x oL oW
    have hzero' : R.coefficient (p / 11) = 0 := by
      funext y; funext rL; funext rW
      exact hzero y rL rW
    by_cases hrem : p % 11 = 0
    · simp [MixedComplexRecipe.derivative, hrem, hzero']
    · simp [MixedComplexRecipe.derivative, hrem, hzero']
  · right
    rw [hrate]
    exact hcharge

private theorem separatedRecipe_chargeSupport :
    mixedRecipeChargeSupport (mixedSeparatedComplexRecipe S c₀) c₀ := by
  classical
  intro p
  by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = p
  · right
    simp only [mixedSeparatedComplexRecipe, dif_pos h]
    rcases h.choose with _ | ⟨ν, B, l, e⟩
    · by_cases hd : S.damped
      · simp [mixedSeparatedMonomial, mixedMainChargeSet, hd]
      · simp [mixedSeparatedMonomial, mixedMainChargeSet, hd]
    · have hν : (ν : ℝ) ∈ mixedTreeChargeSet S c₀ := ν.property
      have hrate :
          ((ν : ℝ) - (B : ℝ) * c₀) + c₀ * (B : ℝ) = (ν : ℝ) := by ring
      change ((ν : ℝ) - (B : ℝ) * c₀) + c₀ * (B : ℝ) ∈ mixedMainChargeSet S c₀
      rw [hrate]
      exact Or.inl hν
  · left
    intro x oL oW
    simp [mixedSeparatedComplexRecipe, h]

private theorem separatedJet_chargeSupport :
    ∀ word : List (Fin a),
      mixedRecipeChargeSupport (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀
  | [] => separatedRecipe_chargeSupport
  | j :: rest => by
      dsimp [MixedComplexRecipe.jet]
      exact mixedRecipeChargeSupport_derivative (separatedJet_chargeSupport rest)
        (mixedDirection (C.layout (Pi.single j 1))) (C.layout (Pi.single j 1)).1
        (C.layout (Pi.single j 1)).2.1

/- Proof sketch. As `MixedComparableChart.value_zero`: every term of the jet of the separated recipe with nonzero coefficient
has charge in the charge set. -/
theorem value_zero : ∀ ν (hν : 0 ≤ ν), ν ∉ mixedMainChargeSet S c₀ → (X.baseRooms.presentation ν hν).value = 0 := by
  intro ν hν hnot
  classical
  ext y
  change mixedSepChargeValue X.baseData (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν
    (X.baseRooms.size ν) (X.baseRooms.enc ν) y = 0
  unfold mixedSepChargeValue
  refine Eq.trans ?_ (tsum_zero : (∑' p : ℕ, (0 : ℂ)) = 0)
  apply tsum_congr
  intro p
  by_cases hp :
      ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 0 +
          c₀ * ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 1 = ν ∧
        ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).clockPower 1 = 0 ∧
        ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).inversePower 1 = 0
  · rcases separatedJet_chargeSupport (S := S) (C := C) (c₀ := c₀) word p with hzero | hcharge
    · simp [hp, hzero]
    · exact False.elim (hnot (hp.1 ▸ hcharge))
  · simp [hp]

end MixedSeparatedChart

end Hilbert16.MixedLayers
