import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedEvaluation
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.Pending.ContinuableClosed
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlannedResponse
/-! # Retained histories for initial chart lifts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.OneRateLayers.PathSupply Hilbert16.TerminalAtlas.InitialChartData

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Tag : Type} {Cr : PacketCore Tag F n b}

/-- Closure under later requests with collar retention at every join between
two bands and prior coverage of demands on the held domains.
Source: 03-separation.tex:106–112,132–147,191–205. -/
def ContinuationClosedAtJoins (G : PacketPathState Cr → Prop) : Prop :=
  ∀ s, G s → ∀ (R : PacketRequest m n k b), LaterRequestExtension s.request R → HeldDemandsKept s.request R →
    ∃ s', G s' ∧ PathContinuationBase s R s' ∧
      (∀ sign j, j ∈ s.request.retainedJoins → j.val + 1 < m →
        ∀ z ∈ ((s'.family.test ()).geometry.room sign j).collar,
          ((s.family.test ()).geometry.room sign j).start < z.re →
            z ∈ ((s.family.test ()).geometry.room sign j).collar) ∧
      R.collarWindowConstant ≤ s'.request.collarWindowConstant

/-- Include a closed class of finite states in the datum's history supply.
Each state comes from an original history or from the chosen class.
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–42,67–77. -/
theorem initialChart_addClosedStatesAtJoins (D : PacketData Cr)
    (G : PacketPathState Cr → Prop) (closed : ContinuationClosedAtJoins G) :
    ∃ (supply : PacketPathSupply Cr D)
      (add : ∀ s : PacketPathState Cr, G s → supply.History),
      (∀ s hs, supply.state (add s hs) = s) ∧
      ∀ h, (∃ old, supply.state h = D.availability.state old) ∨ G (supply.state h) := by
  classical
  let old := D.availability
  let Selected := {s : PacketPathState Cr // G s}
  let Hist := old.History ⊕ Selected
  let state : Hist → PacketPathState Cr := Sum.elim old.state Subtype.val
  let successors (s : Selected) (R : PacketRequest m n k b)
      (hr : LaterRequestExtension s.val.request R) (kept : HeldDemandsKept s.val.request R) :=
    closed s.val s.property R hr kept
  let advance (s : Selected) (R : PacketRequest m n k b)
      (hr : LaterRequestExtension s.val.request R) (kept : HeldDemandsKept s.val.request R) : Selected :=
    ⟨(successors s R hr kept).choose, (successors s R hr kept).choose_spec.1⟩
  have continuation (s : Selected) (R : PacketRequest m n k b)
      (hr : LaterRequestExtension s.val.request R) (kept : HeldDemandsKept s.val.request R) :=
    (successors s R hr kept).choose_spec.2
  let next : ∀ h : Hist, ∀ R : PacketRequest m n k b,
      LaterRequestExtension (state h).request R → HeldDemandsKept (state h).request R → Hist :=
    fun h R hr kept => match h with
      | .inl h => .inl (old.next h R hr kept)
      | .inr s => .inr (advance s R hr kept)
  let supply : PacketPathSupply Cr D := {
    History := Hist
    state := state
    free_rules := fun h => (state h).family.free_rules ()
    next := next
    requested := by
      intro h R hr kept
      cases h with
      | inl h => exact old.requested h R hr kept
      | inr s => exact (continuation s R hr kept).1.1
    compatible := by
      intro h R hr kept
      cases h with
      | inl h => exact old.compatible h R hr kept
      | inr s => exact (continuation s R hr kept).1.2.1
    initial_joins := old.initial_joins
    extension_joins := by
      intro h R hr kept
      cases h with
      | inl h => exact old.extension_joins h R hr kept
      | inr s => exact (continuation s R hr kept).1.2.2.1
    clock_expression := fun h => (state h).family.logarithm_comparisons _
    gap_expressions := fun h j l order => (state h).family.gap_comparisons j l order
    same_path := by
      intro h R hr kept
      cases h with
      | inl h => exact old.same_path h R hr kept
      | inr s => exact (continuation s R hr kept).1.2.2.2.1
    anchor := by
      intro h R hr kept
      cases h with
      | inl h => exact old.anchor h R hr kept
      | inr s => exact (continuation s R hr kept).1.2.2.2.2.1
    lifts := by
      intro h R hr kept
      cases h with
      | inl h => exact old.lifts h R hr kept
      | inr s => exact (continuation s R hr kept).1.2.2.2.2.2.1
    joins := by
      intro h R hr kept
      cases h with
      | inl h => exact old.joins h R hr kept
      | inr s => exact (continuation s R hr kept).1.2.2.2.2.2.2
    join_collars := by
      intro h R hr kept
      cases h with
      | inl h => exact old.join_collars h R hr kept
      | inr s =>
        intro sign j member nextBand z hz after
        exact (continuation s R hr kept).2.1 sign j member nextBand z hz after
    collar_window := by
      intro h R hr kept
      cases h with
      | inl h => exact old.collar_window h R hr kept
      | inr s => exact (continuation s R hr kept).2.2
    through_anchors := by
      intro R targets
      obtain ⟨I, histories, agrees⟩ := old.through_anchors R targets
      exact ⟨I, fun q => .inl (histories q), agrees⟩
  }
  refine ⟨supply, fun s hs => .inr ⟨s, hs⟩, fun _ _ => rfl, ?_⟩
  intro h
  cases h with
  | inl j => exact Or.inl ⟨j, rfl⟩
  | inr s => exact Or.inr s.property

/-- Include a class closed under the full continuation in the datum's
history supply. -/
theorem initialChart_addClosedStates (D : PacketData Cr)
    (G : PacketPathState Cr → Prop) (closed : ContinuationClosed Cr G) :
    ∃ (supply : PacketPathSupply Cr D)
      (add : ∀ s : PacketPathState Cr, G s → supply.History),
      (∀ s hs, supply.state (add s hs) = s) ∧
      ∀ h, (∃ old, supply.state h = D.availability.state old) ∨ G (supply.state h) := by
  apply initialChart_addClosedStatesAtJoins D G
  intro s hs R later _
  obtain ⟨s', selected, source, collars, window⟩ := closed s hs R later
  exact ⟨s', selected, source, fun sign j member _ => collars sign j member, window⟩

/-- Include the continuable finite states in the datum's history supply.
The original histories still supply its independent anchor families.
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–42,67–77. -/
theorem initialChart_addContinuableStates (D : PacketData Cr) :
    ∃ (supply : PacketPathSupply Cr D)
      (add : ∀ s : PacketPathState Cr, Continuable Cr s → supply.History),
      ∀ s hs, supply.state (add s hs) = s := by
  obtain ⟨supply, add, state, _⟩ :=
    initialChart_addClosedStates D (Continuable Cr) (continuable_closed Cr)
  exact ⟨supply, add, state⟩

/-- The fitted constant atlas gives each selected test its actual bounded
state at the specified band tags.
Source: 03-separation.tex:91–109; 04-calculus.tex:46–77,108–122. -/
def initialChart_memberStateAtTags
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm C.free_open subset_rfl R).working ι)
    (tags : ι → Bool → Fin m → FlagLift F)
    (rooms : ∀ i, ChartTestRooms E (A.test i))
    (root : ∀ i, tags i true ⟨0, hm⟩ = tags i false ⟨0, hm⟩)
    (valid : ∀ i sign j, InitialChartBandTagValid (A.test i) sign j (tags i sign j))
    (i : ι) : PacketPathState (initialChartCore C hm E C.freeDomain C.free_open subset_rfl) :=
  let planRoom := initialChartFittedPlan_chart C E hm C.free_open subset_rfl R
  let seed := fun q => initialChart_flagEvaluationAt (tags q) (root q) (rooms q) planRoom (valid q)
  let response := fittedResponse C hm E C.free_open subset_rfl R A seed
  { request := (initialChartFittedPlan C E hm C.free_open subset_rfl R).working
    family := response.family.reindex (fun _ : Unit => i)
    evaluation := fun _ => response.evaluation i
    bounds := response.bounds.onSubfamily (fun _ : Unit => i) }

#print axioms initialChart_addClosedStates
#print axioms initialChart_addClosedStatesAtJoins
#print axioms initialChart_addContinuableStates
#print axioms initialChart_memberStateAtTags

end Hilbert16.LocalElimination
