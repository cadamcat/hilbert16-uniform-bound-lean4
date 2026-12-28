import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
/-!
# The eleven pieces of a recipe derivative at slope zero are one class step
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : MixedSpec}

/-- A shift of a mixed monomial keeps its slope. -/
private lemma mixedMonomialShift_slope (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).slope = μ.slope := by
  unfold mixedMonomialShift
  split <;> rfl

/-- A shift of a mixed monomial keeps its rates. -/
private lemma mixedMonomialShift_rate (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).rate = μ.rate := by
  unfold mixedMonomialShift
  split <;> rfl

/-- A piece keeps the slope and the rates of its monomial. -/
private lemma recipeJetPiece_slope_rate (v : MixedArguments S.left.count S.right.count S.ordinaryDimension)
    (k : ℕ) (s : (MixedCoefficientPoint S → ℂ) × MixedMonomial) :
    (recipeJetPiece v k s).2.slope = s.2.slope ∧ (recipeJetPiece v k s).2.rate = s.2.rate := by
  unfold recipeJetPiece
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact ⟨mixedMonomialShift_slope _ _, mixedMonomialShift_rate _ _⟩

/-- Each piece of the derivative of a holomorphic coefficient is holomorphic on the open set. -/
private lemma recipeJetPiece_analytic (v : MixedArguments S.left.count S.right.count S.ordinaryDimension)
    {O : Set (MixedCoefficientPoint S)} (s : (MixedCoefficientPoint S → ℂ) × MixedMonomial)
    (hs : AnalyticOnNhd ℂ s.1 O) (k : ℕ) : AnalyticOnNhd ℂ (recipeJetPiece v k s).1 O := by
  unfold recipeJetPiece
  split_ifs
  · exact (ContinuousLinearMap.analyticOnNhd (ContinuousLinearMap.apply ℂ ℂ (mixedDirection v).2) Set.univ).comp
      hs.fderiv (Set.mapsTo_univ _ _)
  · exact analyticOnNhd_const.mul hs

/-- The class list of the eleven pieces of the derivative of a term of slope `0` and rates `ρ` in an ambient direction
is equivalent to one class step; the pieces keep slope `0` and the rates. Source: `08-mixed.tex:1366–1408`
(`RecipeDerivative.lean`). -/
theorem recipeJetPiece_classes_equiv (v : MixedArguments S.left.count S.right.count S.ordinaryDimension)
    (ρ : ℝ × ℝ) {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O)
    (s : (MixedCoefficientPoint S → ℂ) × MixedMonomial) (hs : AnalyticOnNhd ℂ s.1 O)
    (hslope : s.2.slope = 0) (hrate : s.2.rate 0 = ρ.1 ∧ s.2.rate 1 = ρ.2) :
    (∀ k, AnalyticOnNhd ℂ (recipeJetPiece v k s).1 O ∧ (recipeJetPiece v k s).2.slope = 0 ∧
        (recipeJetPiece v k s).2.rate 0 = ρ.1 ∧ (recipeJetPiece v k s).2.rate 1 = ρ.2) ∧
      ClockClassEquiv O
        ((List.range 11).map fun k => ((recipeJetPiece v k s).1, mixedMonomialClass (recipeJetPiece v k s).2))
        (clockClassStep ρ (mixedDirection v) (s.1, mixedMonomialClass s.2)) := by
  refine ⟨fun k => ⟨recipeJetPiece_analytic v s hs k, ?_, ?_, ?_⟩, ?_⟩
  · exact ((recipeJetPiece_slope_rate v k s).1).trans hslope
  · rw [(recipeJetPiece_slope_rate v k s).2]; exact hrate.1
  · rw [(recipeJetPiece_slope_rate v k s).2]; exact hrate.2
  · unfold ClockClassEquiv
    intro κ pt _
    have hr : List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
    rw [hr]
    simp only [List.map_cons, List.map_nil, clockClassStep, clockClassSum, List.sum_cons, List.sum_nil, add_zero]
    have hd1 : (mixedDirection v).1.1 = (v.1 : ℂ) := rfl
    have hd2 : (mixedDirection v).1.2 = (v.2.1 : ℂ) := rfl
    have hk1 : ((mixedMonomialClass s.2).1 : ℂ) = (s.2.clockPower 0 : ℂ) - (s.2.inversePower 0 : ℂ) := by
      simp [mixedMonomialClass]
    have hk2 : ((mixedMonomialClass s.2).2 : ℂ) = (s.2.clockPower 1 : ℂ) - (s.2.inversePower 1 : ℂ)
        + (s.2.detuningPower : ℂ) - (s.2.inverseDetuningPower : ℂ) := by
      simp [mixedMonomialClass]
    have T0 : (if mixedMonomialClass (recipeJetPiece v 0 s).2 = κ then (recipeJetPiece v 0 s).1 pt else 0) =
        if mixedMonomialClass s.2 = κ then fderiv ℂ s.1 pt (mixedDirection v).2 else 0 := rfl
    have T1 : (if mixedMonomialClass (recipeJetPiece v 1 s).2 = κ then (recipeJetPiece v 1 s).1 pt else 0) =
        if mixedMonomialClass s.2 = κ then -(ρ.1 : ℂ) * (v.1 : ℂ) * s.1 pt else 0 := by
      have h2 : (recipeJetPiece v 1 s).2 = s.2 := rfl
      have h1 : (recipeJetPiece v 1 s).1 pt = -((s.2.rate 0 : ℝ) : ℂ) * (v.1 : ℂ) * s.1 pt := rfl
      rw [hrate.1] at h1
      rw [h2, h1]
    have T6 : (if mixedMonomialClass (recipeJetPiece v 6 s).2 = κ then (recipeJetPiece v 6 s).1 pt else 0) =
        if mixedMonomialClass s.2 = κ then -(ρ.2 : ℂ) * (v.2.1 : ℂ) * s.1 pt else 0 := by
      have h2 : (recipeJetPiece v 6 s).2 = s.2 := rfl
      have h1 : (recipeJetPiece v 6 s).1 pt = -((s.2.rate 1 : ℝ) : ℂ) * (v.2.1 : ℂ) * s.1 pt := rfl
      rw [hrate.2] at h1
      rw [h2, h1]
    have T4 : (if mixedMonomialClass (recipeJetPiece v 4 s).2 = κ then (recipeJetPiece v 4 s).1 pt else 0) = 0 := by
      simp [recipeJetPiece, mixedMonomialFactor, hslope]
    have T5 : (if mixedMonomialClass (recipeJetPiece v 5 s).2 = κ then (recipeJetPiece v 5 s).1 pt else 0) = 0 := by
      simp [recipeJetPiece, mixedMonomialFactor, hslope]
    have T2 : (if mixedMonomialClass (recipeJetPiece v 2 s).2 = κ then (recipeJetPiece v 2 s).1 pt else 0) =
        if ((mixedMonomialClass s.2).1 - 1, (mixedMonomialClass s.2).2) = κ then
          (s.2.clockPower 0 : ℂ) * (v.1 : ℂ) * s.1 pt else 0 := by
      have h1 : (recipeJetPiece v 2 s).1 pt = (s.2.clockPower 0 : ℂ) * (v.1 : ℂ) * s.1 pt := rfl
      by_cases ha : s.2.clockPower 0 = 0
      · rw [h1, ha]; simp
      · have h2 : (recipeJetPiece v 2 s).2 = {s.2 with clockPower := Function.update s.2.clockPower 0 (s.2.clockPower 0 - 1)} := rfl
        have hc : mixedMonomialClass (recipeJetPiece v 2 s).2 =
            ((mixedMonomialClass s.2).1 - 1, (mixedMonomialClass s.2).2) := by
          rw [h2]
          simp only [mixedMonomialClass, Function.update_self]
          refine Prod.ext ?_ rfl
          simp only
          omega
        rw [hc, h1]
    have T3 : (if mixedMonomialClass (recipeJetPiece v 3 s).2 = κ then (recipeJetPiece v 3 s).1 pt else 0) =
        if ((mixedMonomialClass s.2).1 - 1, (mixedMonomialClass s.2).2) = κ then
          -(s.2.inversePower 0 : ℂ) * (v.1 : ℂ) * s.1 pt else 0 := by
      have h1 : (recipeJetPiece v 3 s).1 pt = -(s.2.inversePower 0 : ℂ) * (v.1 : ℂ) * s.1 pt := rfl
      have hc : mixedMonomialClass (recipeJetPiece v 3 s).2 =
          ((mixedMonomialClass s.2).1 - 1, (mixedMonomialClass s.2).2) := by
        have h2 : (recipeJetPiece v 3 s).2 = {s.2 with inversePower := Function.update s.2.inversePower 0 (s.2.inversePower 0 + 1)} := rfl
        rw [h2]
        simp only [mixedMonomialClass, Function.update_self]
        refine Prod.ext ?_ rfl
        simp only
        push_cast
        ring
      rw [hc, h1]
    have T7 : (if mixedMonomialClass (recipeJetPiece v 7 s).2 = κ then (recipeJetPiece v 7 s).1 pt else 0) =
        if ((mixedMonomialClass s.2).1, (mixedMonomialClass s.2).2 - 1) = κ then
          (s.2.clockPower 1 : ℂ) * (v.2.1 : ℂ) * s.1 pt else 0 := by
      have h1 : (recipeJetPiece v 7 s).1 pt = (s.2.clockPower 1 : ℂ) * (v.2.1 : ℂ) * s.1 pt := rfl
      by_cases ha : s.2.clockPower 1 = 0
      · rw [h1, ha]; simp
      · have h2 : (recipeJetPiece v 7 s).2 = {s.2 with clockPower := Function.update s.2.clockPower 1 (s.2.clockPower 1 - 1)} := rfl
        have hc : mixedMonomialClass (recipeJetPiece v 7 s).2 =
            ((mixedMonomialClass s.2).1, (mixedMonomialClass s.2).2 - 1) := by
          rw [h2]
          simp only [mixedMonomialClass, Function.update_self]
          refine Prod.ext rfl ?_
          simp only
          omega
        rw [hc, h1]
    have T8 : (if mixedMonomialClass (recipeJetPiece v 8 s).2 = κ then (recipeJetPiece v 8 s).1 pt else 0) =
        if ((mixedMonomialClass s.2).1, (mixedMonomialClass s.2).2 - 1) = κ then
          -(s.2.inversePower 1 : ℂ) * (v.2.1 : ℂ) * s.1 pt else 0 := by
      have h1 : (recipeJetPiece v 8 s).1 pt = -(s.2.inversePower 1 : ℂ) * (v.2.1 : ℂ) * s.1 pt := rfl
      have hc : mixedMonomialClass (recipeJetPiece v 8 s).2 =
          ((mixedMonomialClass s.2).1, (mixedMonomialClass s.2).2 - 1) := by
        have h2 : (recipeJetPiece v 8 s).2 = {s.2 with inversePower := Function.update s.2.inversePower 1 (s.2.inversePower 1 + 1)} := rfl
        rw [h2]
        simp only [mixedMonomialClass, Function.update_self]
        refine Prod.ext rfl ?_
        simp only
        push_cast
        ring
      rw [hc, h1]
    have T9 : (if mixedMonomialClass (recipeJetPiece v 9 s).2 = κ then (recipeJetPiece v 9 s).1 pt else 0) =
        if ((mixedMonomialClass s.2).1, (mixedMonomialClass s.2).2 - 1) = κ then
          (s.2.detuningPower : ℂ) * (v.2.1 : ℂ) * s.1 pt else 0 := by
      have h1 : (recipeJetPiece v 9 s).1 pt = (s.2.detuningPower : ℂ) * (v.2.1 : ℂ) * s.1 pt := rfl
      by_cases ha : s.2.detuningPower = 0
      · rw [h1, ha]; simp
      · have h2 : (recipeJetPiece v 9 s).2 = {s.2 with detuningPower := s.2.detuningPower - 1} := rfl
        have hc : mixedMonomialClass (recipeJetPiece v 9 s).2 =
            ((mixedMonomialClass s.2).1, (mixedMonomialClass s.2).2 - 1) := by
          rw [h2]
          simp only [mixedMonomialClass]
          refine Prod.ext rfl ?_
          simp only
          omega
        rw [hc, h1]
    have T10 : (if mixedMonomialClass (recipeJetPiece v 10 s).2 = κ then (recipeJetPiece v 10 s).1 pt else 0) =
        if ((mixedMonomialClass s.2).1, (mixedMonomialClass s.2).2 - 1) = κ then
          -(s.2.inverseDetuningPower : ℂ) * (v.2.1 : ℂ) * s.1 pt else 0 := by
      have h1 : (recipeJetPiece v 10 s).1 pt = -(s.2.inverseDetuningPower : ℂ) * (v.2.1 : ℂ) * s.1 pt := rfl
      have hc : mixedMonomialClass (recipeJetPiece v 10 s).2 =
          ((mixedMonomialClass s.2).1, (mixedMonomialClass s.2).2 - 1) := by
        have h2 : (recipeJetPiece v 10 s).2 = {s.2 with inverseDetuningPower := s.2.inverseDetuningPower + 1} := rfl
        rw [h2]
        simp only [mixedMonomialClass]
        refine Prod.ext rfl ?_
        simp only
        push_cast
        ring
      rw [hc, h1]
    rw [T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, hd1, hd2, hk1, hk2]
    split_ifs <;> ring

end Hilbert16.MixedLayers
