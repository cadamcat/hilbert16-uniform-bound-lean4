import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

theorem germ_coefficient_mem (X : MixedSeparatedChart G c₀ word A) :
    (mixedComplexLayout C (fun j => (X.baseData.bounded j).value (complexify b))).2 ∈
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) := by
  obtain ⟨q, hq⟩ := X.reference.exists
  have hcentral := (interior_subset hq).2 b
    (Metric.mem_ball_self (X.baseExtension.restrict X.radius X.radius_pos).radius_positive)
  have hord : complexOrdinaryPart
      (complexify (Fin.append b (fun j => D.reference q (Fin.natAdd n j)))) = complexify b := by
    funext j
    simp [complexOrdinaryPart, complexify]
  have hbox := hcentral.2.2
  simpa only [MixedChartData.point, MixedChartData.restrict, FlagOrdinaryExtension.restrict,
    hord] using hbox

theorem zero_mem_room (X : MixedSeparatedChart G c₀ word A) (Q : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((0 : Fin (Q + 2 * m + 2) → ℂ), complexify b) ∈
      mixedSepRoom G X.baseData c₀ Q ρ := by
  refine ⟨germ_mem_mixedChartData_ordinaryDomain X.baseData, germ_coefficient_mem X, ?_, ?_, ?_, ?_⟩
  · simp [mixedSepThetaL]
  · simp [mixedSepThetaH]
  · simpa [mixedSepDelta] using hρ
  · simpa using hρ

theorem presentation_smallAnalytic (X : MixedSeparatedChart G c₀ word A)
    (ν : ℝ) (hν : 0 ≤ ν) :
    (X.baseRooms.presentation ν hν).SmallAnalytic (X.baseRooms.presentation ν hν).value := by
  let P := X.baseRooms.presentation ν hν
  have h0 := zero_mem_room X (X.baseRooms.size ν) (X.baseRooms.radius_pos ν)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp ((X.baseRooms.room_open ν).mem_nhds h0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ρ, interior v, hρ, isOpen_interior, mem_interior_iff_mem_nhds.mpr hv, ?_⟩
  exact (X.baseRooms.analytic ν hν).mono ((Set.prod_mono hball interior_subset).trans huv)

theorem presentation_coeff (X : MixedSeparatedChart G c₀ word A)
    (ν : ℝ) (hν : 0 ≤ ν) (e : Space m) :
    ((X.baseRooms.presentation ν hν).flagEvaluation (X.baseRooms.presentation ν hν).value).coeff
        (exponentOfCoordinates m e) =
      ordinaryGermAt b (fun t =>
        (X.baseRooms.presentation ν hν).extract m le_rfl e (Fin.append (complexify t) 0)) := by
  exact mlb_presentation_coeff _ (presentation_smallAnalytic X ν hν)
    (germ_mem_mixedChartData_ordinaryDomain X.baseData) e

theorem box_mono {S : MixedSpec} {rE rv rp rE' rv' rp' : ℝ}
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedCoefficientBox S rE rv rp)
    (hE : rE ≤ rE') (hv : rv ≤ rv') (hp : rp ≤ rp') :
    x ∈ mixedCoefficientBox S rE' rv' rp' := by
  exact ⟨hx.1.trans_le hE, hx.2.1.trans_le hE,
    hx.2.2.1.trans_le hv, hx.2.2.2.trans_le hp⟩

theorem zero_mem_wide_room (X : MixedSeparatedChart G c₀ word A) (Q : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ((0 : Fin (Q + 2 * m + 2) → ℂ), complexify b) ∈
      mixedSepWideRoom G X.baseData c₀ Q ρ := by
  refine ⟨germ_mem_mixedChartData_ordinaryDomain X.baseData,
    box_mono (germ_coefficient_mem X) ?_ ?_ ?_, ?_, ?_, ?_, ?_⟩
  · linarith [(mixedTreeSize G).amplitude_positive]
  · linarith [(mixedTreeSize G).input_positive]
  · linarith [(mixedTreeSize G).parameter_positive]
  · simp [mixedSepThetaL]
  · simp [mixedSepThetaH]
  · simpa [mixedSepDelta] using (mul_pos (by norm_num : (0 : ℝ) < 2) hρ)
  · simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hρ)

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
