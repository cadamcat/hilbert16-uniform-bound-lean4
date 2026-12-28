import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.OneRateLayers.PathSupply.Continuation
/-! # Polynomial availability on its selected finite states -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {targets : PacketTargets C R} {names : List (RateExpression m)}

/-- Read one member of the actual anchor family as a bounded finite state.
The point, lifts and estimates come from the same member.
Source: 03-separation.tex:91–112,1211–1287,1335–1392; 04-calculus.tex:34–77. -/
def polynomialAnchorState (I : IndependentAnchorTests targets names)
    (bounds : DifferentiatedPacketBounds I.family I.evaluation) (q : ℕ) : PacketPathState C where
  request := R
  family := I.family.reindex (fun _ => q)
  evaluation := fun _ => I.evaluation q
  bounds := bounds.reindex (fun _ => q)

/-- The state's growth retains the request-level constant of the whole
polynomial anchor family.
Source: 03-separation.tex:91–112,1335–1392; 04-calculus.tex:288–304. -/
theorem polynomialAnchorState_growth (I : IndependentAnchorTests targets names)
    (bounds : DifferentiatedPacketBounds I.family I.evaluation) (q : ℕ)
    (L : PacketRequest m n k b) (constant : ℝ)
    (growth : PacketLabelGrowth I.family I.evaluation L constant) :
    PacketLabelGrowth (polynomialAnchorState I bounds q).family
      (polynomialAnchorState I bounds q).evaluation L constant :=
  framePolyLabelGrowth_reindex I.family I.evaluation (fun _ => q) L constant growth

/-- The selected histories carry one fixed growth function. Continuation
can select a later finite state while keeping the previous path and joins.
Source: 03-separation.tex:91–112,146–148,203–204,1211–1287;
04-calculus.tex:34–77,288–304. -/
structure PolynomialHistoryStates
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (growth : PacketRequest m n k b → ℝ) where
  History : Type
  state : History → PacketPathState C
  planned_joins : ∀ R, (plan R).working.retainedJoins = R.retainedJoins
  next : ∀ h R', LaterRequestExtension (state h).request R' →
    HeldDemandsKept (state h).request R' →
    ∃ h', PathContinuationBase (state h) R' (state h') ∧
      (∀ sign j, j ∈ (state h).request.retainedJoins → j.val + 1 < m →
        ∀ z ∈ (((state h').family.test ()).geometry.room sign j).collar,
          (((state h).family.test ()).geometry.room sign j).start < z.re →
          z ∈ (((state h).family.test ()).geometry.room sign j).collar) ∧
      R'.collarWindowConstant ≤ (state h').request.collarWindowConstant
  through : ∀ (R : PacketRequest m n k b) (T : PacketTargets C (plan R).working),
    ∃ (I : IndependentAnchorTests T (plan R).comparisons)
      (B : DifferentiatedPacketBounds I.family I.evaluation) (h : ℕ → History),
        ∀ q, state (h q) = polynomialAnchorState I B q
  state_growth : ∀ h L, L.Refines (state h).request →
    PacketLabelGrowth (state h).family (state h).evaluation L (growth L)

/-- A supply of continued polynomial states furnishes the datum's history
tree on those states and at the requested anchor tests.
Source: 03-separation.tex:91–112,1211–1287,1335–1392; 04-calculus.tex:34–77. -/
def PolynomialHistoryStates.availability {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {growth : PacketRequest m n k b → ℝ} (H : PolynomialHistoryStates plan growth) :
    PacketAvailability C plan where
  History := H.History
  state := H.state
  free_rules := fun h => (H.state h).family.free_rules ()
  next := fun h R hr words => (H.next h R hr words).choose
  requested := fun h R hr words => (H.next h R hr words).choose_spec.1.1
  compatible := fun h R hr words => (H.next h R hr words).choose_spec.1.2.1
  initial_joins := H.planned_joins
  extension_joins := fun h R hr words => (H.next h R hr words).choose_spec.1.2.2.1
  clock_expression := fun h => (H.state h).family.logarithm_comparisons _
  gap_expressions := fun h j l order => (H.state h).family.gap_comparisons j l order
  same_path := fun h R hr words => (H.next h R hr words).choose_spec.1.2.2.2.1
  anchor := fun h R hr words => (H.next h R hr words).choose_spec.1.2.2.2.2.1
  lifts := fun h R hr words => (H.next h R hr words).choose_spec.1.2.2.2.2.2.1
  joins := fun h R hr words => (H.next h R hr words).choose_spec.1.2.2.2.2.2.2
  join_collars := fun h R hr words => (H.next h R hr words).choose_spec.2.1
  collar_window := fun h R hr words => (H.next h R hr words).choose_spec.2.2
  through_anchors := by
    intro L T
    obtain ⟨I, B, h, exactState⟩ := H.through L T
    refine ⟨I, h, fun q => ?_⟩
    rw [exactState q]
    exact ⟨rfl, HEq.rfl, rfl⟩

theorem PolynomialHistoryStates.availability_growth
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {growth : PacketRequest m n k b → ℝ} (H : PolynomialHistoryStates plan growth) :
    AvailabilityLabelGrowth H.availability growth :=
  H.state_growth

#print axioms polynomialAnchorState_growth
#print axioms PolynomialHistoryStates.availability
#print axioms PolynomialHistoryStates.availability_growth

end Hilbert16.CleanRoom.JointGrowth
