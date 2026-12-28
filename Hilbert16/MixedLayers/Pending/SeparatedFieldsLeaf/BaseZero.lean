import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepRooms
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ZeroCost
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private abbrev base_dichotomy := @(existing% Hilbert16.MixedLayers.sep_base_coeff_dichotomy from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev monomial_index := @(existing% Hilbert16.MixedLayers.sep_recipe_monomial_of_index from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev coefficient_index := @(existing% Hilbert16.MixedLayers.sep_recipe_coeff_of_index from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev sum_witness := @(existing% Hilbert16.MixedLayers.sep_separatedSum_witness from Hilbert16.MixedLayers.Pending.MixedSepRooms)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

def netClockPower (μ : MixedMonomial) : ℤ :=
  (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower

theorem base_zero_shape (X : MixedSeparatedChart G c₀ word A) (p : ℕ)
    (hlive : (mixedSeparatedComplexRecipe S c₀).coefficient p ≠ 0)
    (hcharge : ((mixedSeparatedComplexRecipe S c₀).monomial p).rate 0 +
      c₀ * ((mixedSeparatedComplexRecipe S c₀).monomial p).rate 1 = 0) :
    ((mixedSeparatedComplexRecipe S c₀).monomial p).rate 1 = 0 ∧
      netClockPower ((mixedSeparatedComplexRecipe S c₀).monomial p) ≤ 0 ∧
      ((mixedSeparatedComplexRecipe S c₀).monomial p).inverseDetuningPower = 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hlive
  obtain ⟨oL, hx⟩ := Function.ne_iff.mp hx
  obtain ⟨oW, hx⟩ := Function.ne_iff.mp hx
  rcases base_dichotomy c₀ p with hall | ⟨idx, hi⟩
  · exact False.elim (hx (hall x oL oW))
  have hm : (mixedSeparatedComplexRecipe S c₀).monomial p = mixedSeparatedMonomial c₀ idx := by
    rw [← hi]
    exact monomial_index c₀ idx
  have hc := coefficient_index c₀ idx x oL oW
  rw [hi] at hc
  cases idx with
  | none =>
    by_cases hd : S.damped = true
    · have hz : c₀ = 0 := by simpa [hm, mixedSeparatedMonomial, hd] using hcharge
      exact False.elim (X.ratio_pos.ne' hz)
    · simp [hm, mixedSeparatedMonomial, hd, netClockPower]
  | some idx =>
    obtain ⟨ν, B, l, e⟩ := idx
    have hν : (ν : ℝ) = 0 := by
      simpa [hm, mixedSeparatedMonomial, mul_comm c₀ (B : ℝ)] using hcharge
    rw [hc] at hx
    obtain ⟨T, _, hcf⟩ := sum_witness c₀ (ν : ℝ) B l e hx
    rw [hν] at hcf
    obtain ⟨hB, hl, he⟩ := zero_coefficient_shape X T B l e hcf
    have hneg : (-e).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    simp [hm, mixedSeparatedMonomial, hB, hl, hneg, netClockPower]

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
