import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.SeparatedFieldsArrayBefore
import Hilbert16.MixedLayers.Pending.SeparatedFieldsBoxRoomOpenMem
import Hilbert16.MixedLayers.Pending.SeparatedFieldsCentralCover
import Hilbert16.MixedLayers.Pending.SeparatedFieldsChargeSlot
import Hilbert16.MixedLayers.Pending.SeparatedFieldsExponentBefore
import Hilbert16.MixedLayers.Pending.SeparatedFieldsExtractSmall
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLaterBound
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeadChild
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf
import Hilbert16.MixedLayers.Pending.SeparatedFieldsMonoidFinite
import Hilbert16.MixedLayers.Pending.SeparatedFieldsValueZero
import Hilbert16.MixedLayers.Pending.SeparatedPrefixBall
import Hilbert16.MixedLayers.Pending.SeparatedZeroSection
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Separated chart choices as charge charts

Source: `08-mixed.tex:468–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

theorem sepRoom_sub_wide (ν : ℝ) :
    mixedSepRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) ⊆
      mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) := by
  rintro y ⟨h1, h2, h3, h4, h5, h6⟩
  have hρ := X.baseRooms.radius_pos ν
  refine ⟨h1, ⟨h2.1.trans_le ?_, h2.2.1.trans_le ?_, h2.2.2.1.trans_le ?_, h2.2.2.2.trans_le ?_⟩, by linarith,
    by linarith, by linarith, by linarith⟩
  · linarith [(mixedTreeSize G).amplitude_positive]
  · linarith [(mixedTreeSize G).amplitude_positive]
  · linarith [(mixedTreeSize G).input_positive]
  · linarith [(mixedTreeSize G).parameter_positive]

/-- The detuning vanishes through the first clock's leading node. -/
private theorem charge_detuningCoeff_zero_before_lead
    (X : MixedSeparatedChart G c₀ word A) (l : Fin m)
    (hl : l ≤ mixedLeadNode A) : mixedDetuningCoeff A c₀ l = 0 := by
  classical
  by_contra hne
  have hmem : l ∈ Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hmin : (Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0)).min ≤ l :=
    Finset.min_le hmem
  have hdet : mixedLeadNode A < mixedDetuningNode A c₀ := X.detuning_lead
  change (Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0)).min ≤ l at hmin
  cases hlead : leadIndex (mixedDetuningCoeff A c₀) with
  | top =>
      have hnode : mixedDetuningNode A c₀ = mixedLeadNode A := by
        unfold mixedDetuningNode
        rw [hlead]
        rfl
      rw [hnode] at hdet
      exact (lt_irrefl _) hdet
  | coe j =>
      have hnode : mixedDetuningNode A c₀ = j := by
        unfold mixedDetuningNode
        rw [hlead]
        rfl
      have hlt : mixedLeadNode A < j := by rw [hnode] at hdet; exact hdet
      change leadIndex (mixedDetuningCoeff A c₀) ≤ (l : WithTop (Fin m)) at hmin
      rw [hlead] at hmin
      have hjl : j ≤ l := WithTop.coe_le_coe.mp hmin
      exact (not_lt_of_ge (le_trans hjl hl)) hlt

/-- A separated chart choice is a charge chart. -/
def toChargeChart (hC : (mixedTreeSize G).Compatible C) : MixedChargeChart G c₀ word A where
  baseExtension := X.baseExtension
  baseData := X.baseData
  radius := X.radius
  radius_pos := X.radius_pos
  ball_inside := X.ball_inside
  passage := X.passage
  reference := X.reference
  nodes_pos := X.nodes_pos
  ratio_pos := X.ratio_pos
  clock_lead := X.clock_lead
  clock_ratio := by
    have hzero := charge_detuningCoeff_zero_before_lead X (mixedLeadNode A) le_rfl
    change clockCoefficients (A.clockExpression 1) (mixedLeadNode A) -
      c₀ * clockCoefficients (A.clockExpression 0) (mixedLeadNode A) = 0 at hzero
    exact sub_eq_zero.mp hzero
  chargeSet := mixedMainChargeSet S c₀
  pres := fun ν hν => X.baseRooms.presentation ν hν
  pres_ordinary := fun _ _ => rfl
  monoid_finite := X.monoid_finite
  exponent_before := X.exponent_before
  charge_slot := X.charge_slot
  value_zero := X.value_zero
  boxRoom := X.boxRoom
  boxRoom_open := (X.boxRoom_open_mem hC).1
  germ_mem_boxRoom := (X.boxRoom_open_mem hC).2
  boxRoom_sub := fun _ hw => hw
  extraWeight := 4 * ∑ l, |mixedRatioCoeff A l| + 4 * ∑ l, |mixedDetuningRatioCoeff A c₀ l| +
    4 * (1 + ∑ l, |mixedDetuningCoeff A c₀ l|) / (mixedLeadCoeff A * min 1 X.passage.ratioRadius)
  extraWeight_nonneg := by
    have := mixedLeadCoeff_pos A
    have := X.passage.ratioRadius_positive
    positivity
  prefix_ball := X.prefix_ball
  extract_small := X.extract_small
  central_cover := X.central_cover
  lead_child := X.lead_child
  expansion := X.expansion
  wideRoom := fun ν _ => mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν)
  wideRoom_open := fun ν _ => X.baseRooms.wide_open ν
  room_sub_wide := fun ν _ => X.sepRoom_sub_wide ν
  wide_analytic := fun ν hν => X.baseRooms.wide_analytic ν hν
  later_bound := X.later_bound
  zero_section_bound := fun ν hν => X.zero_section_bound ν hν
  array := mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C) A
  array_before := X.array_before
  leaf := X.leaf

end MixedSeparatedChart

end Hilbert16.MixedLayers
