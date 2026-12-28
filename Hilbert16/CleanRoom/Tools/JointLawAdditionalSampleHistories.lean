import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Continuation
/-! # Availability with additional continued sample states -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.PacketAvailability

open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}

/-- Later requests within a class of states have the ordinary path,
retained joins, entering-collar window and adjacent collar inclusions
of packet availability.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287;
04-calculus.tex:34–77,223–241,795–817. -/
def ContinuesStates (G : PacketPathState C → Prop) : Prop :=
  ∀ s, G s → ∀ R, LaterRequestExtension s.request R → HeldDemandsKept s.request R →
    ∃ t, G t ∧ PathContinuationBase s R t ∧
      (∀ sign j, j ∈ s.request.retainedJoins → j.val + 1 < m →
        ∀ z ∈ ((t.family.test ()).geometry.room sign j).collar,
          ((s.family.test ()).geometry.room sign j).start < z.re →
          z ∈ ((s.family.test ()).geometry.room sign j).collar) ∧
      R.collarWindowConstant ≤ t.request.collarWindowConstant

/-- A sample continuation can add its actual bounded states to a
packet availability. The original anchor data still cover all target
sequences, and the sample states have continuations at later requests
within their chosen class.
Source: 03-separation.tex:91–112,1211–1287;
04-calculus.tex:223–241,663–694,795–817. -/
def withContinuedStates (V : PacketAvailability C plan) (G : PacketPathState C → Prop)
    (closed : ContinuesStates G) : PacketAvailability C plan := by
  let state : V.History ⊕ {s // G s} → PacketPathState C := Sum.elim V.state Subtype.val
  have continued (h : V.History ⊕ {s // G s}) (R : PacketRequest m n k b)
      (later : LaterRequestExtension (state h).request R) (words : HeldDemandsKept (state h).request R) :
      ∃ h', PathContinuationBase (state h) R (state h') ∧
        (∀ sign j, j ∈ (state h).request.retainedJoins → j.val + 1 < m →
          ∀ z ∈ (((state h').family.test ()).geometry.room sign j).collar,
            (((state h).family.test ()).geometry.room sign j).start < z.re →
            z ∈ (((state h).family.test ()).geometry.room sign j).collar) ∧
        R.collarWindowConstant ≤ (state h').request.collarWindowConstant := by
    cases h with
    | inl h =>
      let next := V.next h R later words
      exact ⟨Sum.inl next, ⟨V.requested h R later words, V.compatible h R later words, V.extension_joins h R later words,
        V.same_path h R later words, V.anchor h R later words, V.lifts h R later words, V.joins h R later words⟩,
        V.join_collars h R later words, V.collar_window h R later words⟩
    | inr h =>
      obtain ⟨next, member, base, collars, window⟩ := closed h.val h.property R later words
      exact ⟨Sum.inr ⟨next, member⟩, base, collars, window⟩
  exact {
    History := V.History ⊕ {s // G s}
    state := state
    free_rules := fun h => (state h).family.free_rules ()
    next := fun h R later words => (continued h R later words).choose
    requested := fun h R later words => (continued h R later words).choose_spec.1.1
    compatible := fun h R later words => (continued h R later words).choose_spec.1.2.1
    initial_joins := V.initial_joins
    extension_joins := fun h R later words => (continued h R later words).choose_spec.1.2.2.1
    clock_expression := fun h => (state h).family.logarithm_comparisons _
    gap_expressions := fun h i j order => (state h).family.gap_comparisons i j order
    same_path := fun h R later words => (continued h R later words).choose_spec.1.2.2.2.1
    anchor := fun h R later words => (continued h R later words).choose_spec.1.2.2.2.2.1
    lifts := fun h R later words => (continued h R later words).choose_spec.1.2.2.2.2.2.1
    joins := fun h R later words => (continued h R later words).choose_spec.1.2.2.2.2.2.2
    join_collars := fun h R later words => (continued h R later words).choose_spec.2.1
    collar_window := fun h R later words => (continued h R later words).choose_spec.2.2
    through_anchors := by
      intro R T
      obtain ⟨I, history, member⟩ := V.through_anchors R T
      exact ⟨I, fun i => Sum.inl (history i), member⟩ }

/-- The extended availability has the same growth function on each of
its original and additional selected histories. -/
theorem withContinuedStates_growth (V : PacketAvailability C plan) {G : PacketPathState C → Prop}
    (closed : ContinuesStates G) {growth : PacketRequest m n k b → ℝ}
    (original : AvailabilityLabelGrowth V growth)
    (extra : ∀ s, G s → ∀ L, L.Refines s.request →
      PacketLabelGrowth s.family s.evaluation L (growth L)) :
    AvailabilityLabelGrowth (V.withContinuedStates G closed) growth := by
  intro h L fits
  cases h with
  | inl h => exact original h L fits
  | inr s => exact extra s.val s.property L fits

#print axioms withContinuedStates
#print axioms withContinuedStates_growth

end Hilbert16.Blueprint.PacketAvailability
