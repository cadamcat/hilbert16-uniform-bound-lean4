import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableFlag
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ComparableZeroSection
import Hilbert16.MixedLayers.Pending.MixedCoverage
import Hilbert16.MixedLayers.Pending.MixedLeadChild
import Hilbert16.MixedLayers.Pending.MixedPlanFacts
import Hilbert16.MixedLayers.Pending.MixedRawJetFacts
import Hilbert16.MixedLayers.Pending.ProportionalFields
import Hilbert16.MixedLayers.Pending.ProportionalFieldsArrayBefore
import Hilbert16.MixedLayers.Pending.ProportionalFieldsCentralCover
import Hilbert16.MixedLayers.Pending.ProportionalFieldsChargeSlot
import Hilbert16.MixedLayers.Pending.ProportionalFieldsClockLead
import Hilbert16.MixedLayers.Pending.ProportionalFieldsExponentBefore
import Hilbert16.MixedLayers.Pending.ProportionalFieldsLaterBound
import Hilbert16.MixedLayers.Pending.ProportionalFieldsValueZero
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.PrefixBall
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.PrefixSupport
/-!
# Proportional chart choices as charge charts

Source: `08-mixed.tex:438–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedComparableChart

variable (X : MixedComparableChart G c₀ word A)

/-- The restricted base presentation and the presentation of the restricted rooms have the same
extraction domains. -/
theorem mem_rooms_extractDomain (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (x : ComplexSpace (n + k)) :
    x ∈ ((X.baseRooms.presentation ν hν).restrictBall X.radius X.radius_pos).extractDomain j ↔
      x ∈ (X.rooms.presentation ν hν).extractDomain j := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨(X.baseData.mem_restrict_ordinaryDomain _ _).2 ⟨h1, h2⟩, ?_⟩
    show _ ∈ mixedRoom G (X.baseData.restrict X.radius X.radius_pos) c₀ _ _ _
    rw [MixedChargeRooms.mixedRoom_restrict G X.baseData X.radius X.radius_pos]
    exact ⟨h3, h4⟩
  · rintro ⟨h1, h2⟩
    have h1' := (X.baseData.mem_restrict_ordinaryDomain _ _).1 h1
    have h2' : _ ∈ mixedRoom G (X.baseData.restrict X.radius X.radius_pos) c₀ _ _ _ := h2
    rw [MixedChargeRooms.mixedRoom_restrict G X.baseData X.radius X.radius_pos] at h2'
    exact ⟨⟨h1'.1, h1'.2⟩, h2'.1, h2'.2⟩

theorem mixedRoom_sub_wide (ν : ℝ) :
    mixedRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) X.baseRooms.detuningBound ⊆
      mixedWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) X.baseRooms.detuningBound := by
  rintro y ⟨h1, h2, h3, h4, h5⟩
  have hρ := X.baseRooms.radius_pos ν
  have hH := X.baseRooms.detuningBound_pos
  have B := mixedTreeSize G
  refine ⟨h1, ⟨h2.1.trans_le ?_, h2.2.1.trans_le ?_, h2.2.2.1.trans_le ?_, h2.2.2.2.trans_le ?_⟩, by linarith,
    by linarith, by linarith⟩
  · linarith [(mixedTreeSize G).amplitude_positive]
  · linarith [(mixedTreeSize G).amplitude_positive]
  · linarith [(mixedTreeSize G).input_positive]
  · linarith [(mixedTreeSize G).parameter_positive]

/-- A proportional chart choice is a charge chart. -/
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
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun X.proportional (mixedLeadNode A)
  chargeSet := mixedMainChargeSet S c₀
  pres := fun ν hν => X.baseRooms.presentation ν hν
  pres_ordinary := fun _ _ => rfl
  monoid_finite := by
    have h := mixedExponentMonoid_prefixLeftFinite A X.baseRooms X.ratio_pos X.rates_pos
    have hset : {e | ∃ ν ∈ mixedMainChargeSet S c₀, ∃ hν : 0 ≤ ν, ∃ t,
        e = exponentOfCoordinates m ((X.baseRooms.presentation ν hν).exponent t)} =
        {e | ∃ ν ∈ mixedMainChargeSet S c₀, 0 ≤ ν ∧ ∃ t,
          e = exponentOfCoordinates m (mixedExponent A ν (X.baseRooms.size ν) t)} := by
      ext e
      exact ⟨fun ⟨ν, h1, hν, t, he⟩ => ⟨ν, h1, hν, t, he⟩, fun ⟨ν, h1, hν, t, he⟩ => ⟨ν, h1, hν, t, he⟩⟩
    rw [hset]
    exact h
  exponent_before := X.exponent_before
  charge_slot := X.charge_slot
  value_zero := X.value_zero
  boxRoom := X.boxRoom
  boxRoom_open := (mixedBoxRoom_open_mem X hC).1
  germ_mem_boxRoom := (mixedBoxRoom_open_mem X hC).2
  boxRoom_sub := fun _ hw => ⟨hw.1, hw.2.1⟩
  extraWeight := 4 * ∑ l, |mixedRatioCoeff A l|
  extraWeight_nonneg := by positivity
  prefix_ball := fun j α hl hν => by
    obtain ⟨C₀, ε₀, M, c, h1, h2, h3, h4, h⟩ := mixedPrefix_ball X j α hl hν
    exact ⟨C₀, ε₀, M, c, h1, h2, h3, h4, fun W s hW hs x₀ hx₀ hWx hsx =>
      h W s hW hs x₀ ((X.mem_rooms_extractDomain _ hν j.val x₀).1 hx₀) hWx hsx⟩
  extract_small := fun ν hν => by
    obtain ⟨δ, hδ, h⟩ := mixed_extractDomain_of_small X ν hν
    exact ⟨δ, hδ, fun j x hx hsmall => (X.mem_rooms_extractDomain ν hν j x).2 (h j x hx hsmall)⟩
  central_cover := fun W hW => X.central_cover W (by linarith)
  lead_child := X.lead_child_extract
  expansion := X.expansion
  wideRoom := fun ν _ =>
    mixedWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) X.baseRooms.detuningBound
  wideRoom_open := fun ν _ => X.baseRooms.wide_open ν
  room_sub_wide := fun ν _ => X.mixedRoom_sub_wide ν
  wide_analytic := fun ν hν => X.baseRooms.wide_analytic ν hν
  later_bound := X.later_bound
  zero_section_bound := fun ν hν => X.zero_section_bound ν hν
  array := mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) A
  array_before := X.array_before
  leaf := X.leaf_base hC

end MixedComparableChart

end Hilbert16.MixedLayers
