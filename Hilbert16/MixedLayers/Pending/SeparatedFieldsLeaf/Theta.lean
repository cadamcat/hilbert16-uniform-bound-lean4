import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.MixedSepRooms
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Base
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Private
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.ArrayAlgebra
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

private abbrev small_of_open := @(existing% Hilbert16.MixedLayers.mlb_smallAnalytic_of_open from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev prod_nhd := @(existing% Hilbert16.MixedLayers.mlb_prod_nhd from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev inv_pair := @(existing% Hilbert16.MixedLayers.mlb_flag_inv_mul from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev thetaL_at := @(existing% Hilbert16.MixedLayers.sep_analyticAt_thetaL from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev thetaH_at := @(existing% Hilbert16.MixedLayers.sep_analyticAt_thetaH from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev add_ne := @(existing% Hilbert16.MixedLayers.sep_one_add_ne_zero from Hilbert16.MixedLayers.Pending.MixedSepRooms)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

private theorem analytic_unit_pair {E : FlagChartExtension D} (P : FlagPresentation E)
    {U : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hU : IsOpen U)
    (h₀ : ((0 : Fin P.count → ℂ), complexify b) ∈ U)
    {θ : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hθ : AnalyticOnNhd ℂ θ U) (hne : ∀ y ∈ U, 1 + θ y ≠ 0) :
    P.SmallAnalytic (fun y => 1 + θ y) ∧ P.SmallAnalytic (fun y => (1 + θ y)⁻¹) ∧
      P.flagEvaluation (fun y => 1 + θ y) * P.flagEvaluation (fun y => (1 + θ y)⁻¹) = 1 := by
  have h1 : AnalyticOnNhd ℂ (fun y => 1 + θ y) U := fun y hy => analyticAt_const.add (hθ y hy)
  have h2 : AnalyticOnNhd ℂ (fun y => (1 + θ y)⁻¹) U := fun y hy => (h1 y hy).inv (hne y hy)
  have hs1 := small_of_open P hU h₀ h1
  have hs2 := small_of_open P hU h₀ h2
  refine ⟨hs1, hs2, inv_pair P hs1 hs2 ?_⟩
  obtain ⟨ρ, V, hρ, hV, hb, hprod⟩ := prod_nhd hU h₀
  exact ⟨ρ, V, hρ, hV, hb, fun y hy => mul_inv_cancel₀ (hne y (hprod hy))⟩

theorem thetaL_pair (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (X.baseRooms.presentation ν hν).SmallAnalytic
        (fun y => 1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y) ∧
      (X.baseRooms.presentation ν hν).SmallAnalytic
        (fun y => (1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y)⁻¹) ∧
      (X.baseRooms.presentation ν hν).flagEvaluation
          (fun y => 1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y) *
        (X.baseRooms.presentation ν hν).flagEvaluation
          (fun y => (1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y)⁻¹) = 1 := by
  apply analytic_unit_pair _ (X.baseRooms.room_open ν)
    (zero_mem_room X (X.baseRooms.size ν) (X.baseRooms.radius_pos ν))
  · intro y hy
    exact thetaL_at X.baseData _ y hy.1
  · intro y hy
    exact add_ne (hy.2.2.1.trans (by norm_num))

theorem thetaH_pair (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (X.baseRooms.presentation ν hν).SmallAnalytic
        (fun y => 1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y) ∧
      (X.baseRooms.presentation ν hν).SmallAnalytic
        (fun y => (1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y)⁻¹) ∧
      (X.baseRooms.presentation ν hν).flagEvaluation
          (fun y => 1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y) *
        (X.baseRooms.presentation ν hν).flagEvaluation
          (fun y => (1 + mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y)⁻¹) = 1 := by
  apply analytic_unit_pair _ (X.baseRooms.room_open ν)
    (zero_mem_room X (X.baseRooms.size ν) (X.baseRooms.radius_pos ν))
  · intro y hy
    exact thetaH_at X.baseData c₀ _ y hy.1
  · intro y hy
    exact add_ne (hy.2.2.2.1.trans (by norm_num))

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
