import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.Family
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FrameBackgrounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Differentiated
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.LabelGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Uniform
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
/-! # Chart responses retaining the datum's planned transition cuts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- On an installed start restriction, narrowing the response keeps the
original complete path and determinations, with the same frame-background
evaluation. The bounds and the planned cuts belong to that response.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,108–122,494–558. -/
theorem chartFramePacket_controlled_response_planned_receipt {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V)
    (hrooms : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i))
    (Q : PacketRequest m n k b)
    (ι : Type) (B : ControlledPacketTests F b (P.data.plan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation P.core (B.test i))
    (covers : B.Covers (P.data.plan Q).comparisons)
    (rooms : ∀ i, ChartTestRooms E (B.test i))
    (taylor : OrdinaryTaylorControl B (P.data.plan Q).working.taylorOrder)
    (retained : Prop)
    (source : retained →
      let rs := P.data.planned_response Q ι B covers ((hrooms Q ι B).2 rooms) seed
      ∃ s a : ι → ℝ,
        (∀ i, PacketTestStartRestriction (B.test i) (rs.family.test i) (s i) (a i)) ∧
        ∀ i, ChartFrameBackgroundEvaluation E P.regular (rs.evaluation i)) :
    ∃ response : FlagPacketResponse B seed,
      (∀ i, ChartTestRooms E (response.family.test i)) ∧
      Nonempty (OrdinaryTaylorControl response.family (P.data.plan Q).working.taylorOrder) ∧
      (∀ i, (response.family.test i).ordinary = (B.test i).ordinary) ∧
      (∀ t ht, (response.bounds.transition t ht).truncation = (P.data.plan Q).truncation t ht) ∧
      (∀ l sign j t ht hm, (response.bounds.background_transition l sign j t ht hm).truncation =
        (P.data.plan Q).backgroundTruncation l sign j t ht hm) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension Q →
        PacketLabelGrowth response.family response.evaluation L
          (P.data.uniform_forward_anchors.growthBound L)) ∧
      (∀ i, (B.test i).workingAnchor ≤ (response.family.test i).workingAnchor) ∧
      (retained → ∀ i,
        (response.family.test i).path = (B.test i).path ∧
        HEq (response.family.test i).geometry.determination (B.test i).geometry.determination ∧
        ChartFrameBackgroundEvaluation E P.regular (response.evaluation i)) ∧
      response.KeepsJoins := by
  classical
  let rs := P.data.planned_response Q ι B covers ((hrooms Q ι B).2 rooms) seed
  obtain ⟨W⟩ := ControlledResponse.narrowedResponse_exists rs
  let Ev := W.restrictedEvaluation
  have hrooms' : ∀ i, ChartTestRooms E (W.family.test i) := fun i =>
    ControlledResponse.chartRooms_of_evaluation P (Ev i) (W.buffer i) (W.outer i) (W.lower i)
  obtain ⟨U⟩ := W.uniformBounds_exists rs.bounds.toUniformPacketBounds
  obtain ⟨ND⟩ := W.differentiatedBounds_exists rs.bounds U
  have after_response (i : ι) (sign : Bool) (j : Fin m) (u : ℝ)
      (hu : ((W.family.test i).geometry.room sign j).start < u) :
      ((rs.family.test i).geometry.room sign j).start < u := by
    rw [(W.family.test i).geometry.common_start, W.start i] at hu
    rw [(rs.family.test i).geometry.common_start]
    exact (le_max_left _ _).trans_lt hu
  let out : FlagPacketResponse B seed := {
    family := W.family
    evaluation := Ev
    bounds := ND.bounds
    same_inputs := by
      intro i
      rcases rs.same_inputs i with ⟨hf, hr, hb, hu, ha, ho⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [W.path i]; exact hf
      · rw [W.path i]; exact hr
      · rw [W.path i]; exact hb
      · rw [W.path i]; exact hu
      · rw [W.path i]; exact ha
      · rw [W.ordinary i]
    domain_subset := fun i sign j => (W.domains i sign j).trans (rs.domain_subset i sign j)
    side_weight := fun i => (W.sideWeight i).trans (rs.side_weight i)
    side_power := fun i => (W.sidePower i).trans (rs.side_power i)
    epsilon := fun i j => ⟨(congrFun (W.epsilon i) j).le.trans (rs.epsilon i j).1,
      fun h => (congrFun (W.epsilon i) j).trans ((rs.epsilon i j).2 h)⟩
    contours := by
      intro i sign j u hu hB
      have h := rs.contours i sign j u (after_response i sign j u hu) hB
      exact ⟨⟨h.1.1.trans (congrFun (W.good i sign j) u).ge,
          fun hj => (congrFun (W.good i sign j) u).trans (h.1.2 hj)⟩,
        (congrFun (W.side i sign j) u).trans h.2⟩
    side_defining := by
      intro i sign j z hz
      rw [W.sideDefining i]
      exact rs.side_defining i sign j z (W.domains i sign j hz)
    cutoff_overlap := fun i c w z hz hseed => rs.cutoff_overlap i c w z hz hseed
    seed_coverage := fun i z hw =>
      PacketTest.coverAt_mono (W.ownerRegion_subset i) (rs.seed_coverage i z hw)
    threshold := rs.threshold
    threshold_expressions := rs.threshold_expressions
    retained_threshold_expressions := by
      intro e he
      obtain ⟨t, ht, heq⟩ := rs.retained_threshold_expressions e he
      exact ⟨t, W.threshold.symm ▸ ht, heq⟩
    family_threshold_expressions := by
      intro e he
      exact rs.family_threshold_expressions e (W.threshold ▸ he)
    family_ready := by
      intro i u hu
      apply rs.family_ready i u
      simpa only [W.threshold, W.path i] using hu
    family_logarithm := by
      intro i sign j z hz
      rw [ControlledResponse.determination_logarithm (W.path i) (W.determination i) sign j j z]
      exact rs.family_logarithm i sign j z (W.domains i sign j hz)
    full_forward_ray := by
      intro i u hu hr sign
      apply (W.family.test i).geometry.root_ray P.core.firstBand P.core.firstBand_zero sign u
      rw [(W.family.test i).geometry.common_start, W.start i]
      apply max_lt
      · have hz := rs.full_forward_ray i u hu hr sign
        simpa only [(rs.family.test i).geometry.common_start, Complex.ofReal_re] using hz.1
      · exact (B.test i).geometry_backstep.le.trans_lt hu
    lifts := fun i sign j => rs.lifts i sign j }
  refine ⟨out, hrooms', ⟨W.taylor taylor⟩, W.ordinary, ?_, ?_, ?_, W.anchor_later, ?_, ?_⟩
  · intro t ht
    exact (ND.transition_cuts t ht).trans
      (P.data.planned_transition Q ι B covers ((hrooms Q ι B).2 rooms) seed t ht)
  · intro l sign j t ht hm
    exact (ND.background_cuts l sign j t ht hm).trans
      (P.data.planned_background Q ι B covers ((hrooms Q ι B).2 rooms) seed l sign j t ht hm)
  · intro L hL
    exact W.labelGrowth L _
      (P.data.planned_growth Q ι B covers ((hrooms Q ι B).2 rooms) seed L hL)
  · intro keep i
    obtain ⟨_, _, restriction, background⟩ := source keep
    have ordinary : (W.family.test i).ordinary = (rs.family.test i).ordinary :=
      (W.ordinary i).trans (restriction i).ordinary.symm
    have preimage : chartFramePreimage (W.family.test i) E.domain =
        chartFramePreimage (rs.family.test i) E.domain := by
      simp only [chartFramePreimage, ordinary]
    refine ⟨(W.path i).trans (restriction i).path,
      (W.determination i).trans (restriction i).determination, ?_⟩
    refine ⟨fun sign j z hz => preimage.symm ▸ (background i).1 sign j (W.domains i sign j hz), ?_⟩
    intro l sign α w z hz
    change ((rs.evaluation i).backgroundRaw l sign α).jet w z = _
    rw [W.input_eq i]
    exact (background i).2 l sign α w z (preimage ▸ hz)
  · have keep := P.planned_keeps Q ι B covers ((hrooms Q ι B).2 rooms) seed
    exact ⟨fun i j => (congrFun (W.epsilon i) j).trans (keep.1 i j),
      fun i sign j u hu hB => (congrFun (W.good i sign j) u).trans
        (keep.2 i sign j u (after_response i sign j u hu) hB)⟩

/-- A planned chart response retains the original ordinary tests, all
planned cuts and label-growth bounds, and a working anchor no earlier than
the input anchor. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem chartFramePacket_controlled_response_planned_inputs {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V)
    (hrooms : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i))
    (R Q : PacketRequest m n k b) (hQ : plannedComplexInterpolationReady P.data R Q)
    (ι : Type) (B : ControlledPacketTests F b (P.data.plan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation P.core (B.test i))
    (covers : B.Covers (P.data.plan Q).comparisons)
    (rooms : ∀ i, ChartTestRooms E (B.test i))
    (taylor : OrdinaryTaylorControl B (P.data.plan Q).working.taylorOrder) :
    ∃ response : FlagPacketResponse B seed,
      (∀ i, ChartTestRooms E (response.family.test i)) ∧
      Nonempty (OrdinaryTaylorControl response.family (P.data.plan Q).working.taylorOrder) ∧
      (∀ i, (response.family.test i).ordinary = (B.test i).ordinary) ∧
      (∀ t ht, (response.bounds.transition t ht).truncation = (P.data.plan Q).truncation t ht) ∧
      (∀ l sign j t ht hm, (response.bounds.background_transition l sign j t ht hm).truncation =
        (P.data.plan Q).backgroundTruncation l sign j t ht hm) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension Q →
        PacketLabelGrowth response.family response.evaluation L
          (P.data.uniform_forward_anchors.growthBound L)) ∧
      ∀ i, (B.test i).workingAnchor ≤ (response.family.test i).workingAnchor := by
  obtain ⟨response, rooms', taylor', ordinary, cuts, background, growth, anchor, _⟩ :=
    chartFramePacket_controlled_response_planned_receipt P hrooms Q ι B seed covers rooms taylor
      False (fun h => h.elim)
  exact ⟨response, rooms', taylor', ordinary, cuts, background, growth, anchor⟩

/-- The native chart response can retain the actual bounds of its planned
response while narrowing the rooms. It keeps the original ordinary tests,
raw and background truncations, and planned-response label growth.
Source: 03-separation.tex:91–205; 04-calculus.tex:46–77,108–122,494–558. -/
theorem chartFramePacket_controlled_response_planned {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V)
    (hrooms : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i))
    (R Q : PacketRequest m n k b) (hQ : plannedComplexInterpolationReady P.data R Q)
    (ι : Type) (B : ControlledPacketTests F b (P.data.plan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation P.core (B.test i))
    (covers : B.Covers (P.data.plan Q).comparisons)
    (rooms : ∀ i, ChartTestRooms E (B.test i))
    (taylor : OrdinaryTaylorControl B (P.data.plan Q).working.taylorOrder) :
    ∃ response : FlagPacketResponse B seed,
      (∀ i, ChartTestRooms E (response.family.test i)) ∧
      Nonempty (OrdinaryTaylorControl response.family (P.data.plan Q).working.taylorOrder) ∧
      (∀ i, (response.family.test i).ordinary = (B.test i).ordinary) ∧
      (∀ t ht, (response.bounds.transition t ht).truncation = (P.data.plan Q).truncation t ht) ∧
      (∀ l sign j t ht hm, (response.bounds.background_transition l sign j t ht hm).truncation =
        (P.data.plan Q).backgroundTruncation l sign j t ht hm) ∧
      ∀ L : PacketRequest m n k b, L.GrowthExtension Q →
        PacketLabelGrowth response.family response.evaluation L
          (P.data.uniform_forward_anchors.growthBound L) := by
  obtain ⟨response, hr, ht, hord, hcuts, hbackground, hgrowth, _⟩ :=
    chartFramePacket_controlled_response_planned_inputs P hrooms R Q hQ ι B seed
      covers rooms taylor
  exact ⟨response, hr, ht, hord, hcuts, hbackground, hgrowth⟩

end Hilbert16.InversePackets.DatumEstimates
