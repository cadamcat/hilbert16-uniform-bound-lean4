import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
/-! # The concrete core and plan of a chart-frame packet

The chart-frame factory retains the chart dispersal's actual core and plan,
so statements about its raw representatives can be transported to the same
packet rather than inferred from its real central function.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The same concrete construction retains both source laws, the original
response and the growth constants before its witness is selected. Starts
for smaller rooms may depend on the individual member.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,90–158. -/
theorem exists_chartFramePacket_with_completeSourceRetention (X : ChartDispersal A word array E) :
    ∃ Q : ChartFramePacket A word E X.freeDomain,
      (Q.core = X.core ∧ HEq Q.data.plan X.plan ∧
      HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (A : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (A.test i)) ∧ Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      Q.data.uniform_forward_anchors.growthBound = X.growthBound ∧
      HEq Q.data.planned_response (suppliedFreePlannedResponse X)) ∧
      Q.growthBound = X.growthBound ∧ Q.growthJetOrder = X.growthJetOrder ∧
      Q.growthSideWeight = X.growthSideWeight ∧
      ∃ W : PacketRegimeWitness X.core, HEq Q.data (suppliedFreePacketDataOf X W) := by
  let Y := X.toFlagRawJet.toAtlas X.nodes_pos
  obtain ⟨W⟩ := Y.nonempty_regime
  let D := X.suppliedFreePacketDataOf W
  have metadata := X.suppliedFreePacketDataOf_chartMetadata W
  have retained := X.suppliedFreePacketDataOf_sourceRetention W
  obtain ⟨hD, hgrowth, hrooms, hresponse, hkeeps, hstates⟩ := metadata
  change D.plan = X.plan at hD
  exact ⟨{ core := X.core
           data := D
           cutoff_values := X.cutoff_values
           cutoff_tags := X.cutoff_tags
           chart_domain := Y.chart_domain
           scale_identity := Y.scale_identity
           background_identity := Y.background_identity
           reference_covered := Y.reference_covered
           actual_jet := Y.actual_jet
           regular := flagChartRegular E
           comparisons := by rw [hD]; exact X.plan_comparisons
           states := by
             intro h
             obtain ⟨hbg, hrooms, R₀, hR₀⟩ := hstates h
             exact ⟨hbg, hrooms, R₀, by simpa only [hD] using hR₀⟩
           logarithm_frame := rfl
           backgroundAtlas_frame := rfl
           realLift_frame := rfl
           ordinaryDomain_frame := rfl
           freeDomain_frame := rfl
           coverageBox := X.coverageBox
           coverageBox_open := X.coverageBox_open
           coverageBox_germ := X.coverageBox_germ
           plan_coverageBox := by
             rw [hD]
             exact X.plan_coverageBox
           family_coverage := by
             rw [hD]
             exact X.family_coverage
           coverage := by
             rw [hD]
             exact X.coverage
           coverage_chart := X.coverage_chart
           plan_keeps := by
             rw [hD]
             exact X.plan_keeps
           plan_fits := by
             rw [hD]
             exact X.plan_fits
           plan_items := by
             rw [hD]
             exact X.plan_items
           plan_held := by
             rw [hD]
             exact X.plan_held
           plan_joinControls := by
             rw [hD]
             intro R
             have hl := X.plan_later R R ⟨PacketRequest.refines_refl R, fun _ _ => le_rfl,
               fun _ hp => hp, le_rfl, le_rfl, fun _ hr hn => absurd hr hn, fun _ ht _ => ht⟩
             exact ⟨X.plan_joins R, fun j hj => le_antisymm ((X.plan R).refines.2.2.2.2.2.1 j)
               (hl.2.1 j hj), hl.2.2.2.2.2.1⟩
           planned_keeps := hkeeps
           growthBound := X.growthBound
           growthBound_sameShape := X.growthBound_sameShape
           chart_bounds := by
             rw [hD]
             exact X.chart_bounds
           growthJetOrder := X.growthJetOrder
           growthJetOrder_le_plan := by
             rw [hD]
             exact X.plan_growthJetOrder
           growthSideWeight := X.growthSideWeight
           growthSideWeight_le_plan := by
             rw [hD]
             exact X.plan_growthSideWeight
           columnStructure := by
             rw [hD]
             exact X.columnStructure
           growth := fun R ι Tf Ev L hq hw _ hrooms hbg hL =>
             X.growth R ι Tf Ev L hq hw hrooms hbg hL }, ⟨rfl, heq_of_eq hD, hrooms, X.tree_array, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    retained.1, retained.2, hgrowth, hresponse⟩, rfl, rfl, rfl, W, HEq.rfl⟩

/-- The same concrete construction retains both source laws, the original
response and the growth constants before its witness is selected. Starts
for smaller rooms may depend on the individual member.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,90–158. -/
theorem exists_chartFramePacket_with_core_and_sourceRetention (X : ChartDispersal A word array E) :
    ∃ Q : ChartFramePacket A word E X.freeDomain,
      Q.core = X.core ∧ HEq Q.data.plan X.plan ∧
      HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (A : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (A.test i)) ∧ Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      Q.data.uniform_forward_anchors.growthBound = X.growthBound ∧
      HEq Q.data.planned_response (suppliedFreePlannedResponse X) := by
  obtain ⟨Q, retained, _⟩ := X.exists_chartFramePacket_with_completeSourceRetention
  exact ⟨Q, retained⟩

/-- A chart dispersal produces a chart-frame packet with its exact concrete
core and plan, retaining the original array and empty item-domain lists.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem exists_chartFramePacket_with_core (X : ChartDispersal A word array E) :
    ∃ Q : ChartFramePacket A word E X.freeDomain,
      Q.core = X.core ∧ HEq Q.data.plan X.plan ∧
      HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (A : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (A.test i)) ∧ Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) := by
  obtain ⟨Q, hcore, hplan, hrooms, harray, htrans, hlabels, huses, _⟩ :=
    X.exists_chartFramePacket_with_core_and_sourceRetention
  exact ⟨Q, hcore, hplan, hrooms, harray, htrans, hlabels, huses⟩

/-- Fitting both ordinary rooms to the smaller chart leaves the finite
items, words and entering prefixes at a held join unchanged.
Source: `03-separation.tex:132–147,191–205`, `04-calculus.tex:46–77,141–158`. -/
theorem restrictPlan_held (X : ChartDispersal A word array E)
    {E' : FlagChartExtension C} (S : X.toFlagRawJet.ChartShrink E') :
    PreparationKeepsHeld (S.jet.toCore X.nodes_pos) (fun R => (X.restrictPlan S R).working) := by
  intro L R zeros kept
  have listed : ListsFixedZeros X.core (E'.fitChartRequest L) :=
    ⟨zeros.1, (zeros.of_core X.core).2⟩
  have fitted : HeldDemandsKept (E'.fitChartRequest L) (E'.fitChartRequest R) :=
    ⟨kept.words, ⟨kept.items.labels, kept.items.uses, kept.items.normalizations,
      kept.items.transitions, kept.items.earlierTransitions⟩, kept.entries⟩
  exact X.plan_held listed fitted

end Hilbert16.OneRateLayers.ChartDispersal
