import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.NativeAnchorContinuation
import Hilbert16.ChartRoomContinuation.RootAnchorGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.NestedChartContinuation
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.Histories
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputFamily
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
/-! # Registration of chart histories with certified growth -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.LocalElimination

private theorem retainedInputTest_of_heq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R S S' : PacketRequest m n k b} {T : PacketTest F n b S} {T' : PacketTest F n b S'}
    (request : S = S') (test : HEq T T') (refines : R.Refines S) (refines' : R.Refines S') :
    retainedInputTest T refines = retainedInputTest T' refines' := by
  subst S'
  cases test
  rfl

private theorem labelGrowth_on_member
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R L : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {K : ℝ}
    (growth : PacketLabelGrowth A E L K) (i : ι) :
    PacketLabelGrowth (A.reindex (fun _ : Unit => i)) (fun _ => E i) L K := by
  obtain ⟨H, shapes, estimates⟩ := growth
  exact ⟨H, shapes, ⟨fun _ => estimates.raw_growth i, fun _ => estimates.side_growth i,
    fun _ => estimates.background_raw_growth i, fun _ => estimates.background_raw_side i⟩⟩

/-- Adjoin a class of chart states that already has exact request-level growth
and is closed under continuation. The prescribed independent anchor families
give the initial entries. Every later entry keeps the growth estimates,
the retained joins and their collars.
Source: `03-separation.tex:91–112,141–147,1211–1287`,
`04-calculus.tex:34–77,288–310`. -/
theorem chartFramePacket_supplyOfGrowthStates
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V) (G : PacketPathState P.core → Prop)
    (closed : ContinuationClosedAtJoins G)
    (growth : ∀ s, G s → ∀ L, L.Refines s.request →
      PacketLabelGrowth s.family s.evaluation L (P.data.uniform_forward_anchors.growthBound L)) :
    ∃ (supply : PacketPathSupply P.core P.data)
      (add : ∀ s : PacketPathState P.core, G s → supply.History),
      AvailabilityLabelGrowth supply P.data.uniform_forward_anchors.growthBound ∧
      ∀ s proof, supply.state (add s proof) = s := by
  classical
  let D := P.data
  let Selected (s : PacketPathState P.core) :=
    Nonempty (RetargetedChartHistory D s) ∨ G s
  have closedSelected : ContinuationClosedAtJoins Selected := by
    intro s hs R later kept
    rcases hs with native | additional
    · obtain ⟨state, cert, rest⟩ := chartFramePacket_nativeHistory_continue P s native R later kept
      exact ⟨state, Or.inl cert, rest⟩
    · obtain ⟨state, cert, rest⟩ := closed s additional R later kept
      exact ⟨state, Or.inr cert, rest⟩
  let History := {s : PacketPathState P.core // Selected s}
  let successors (h : History) (R : PacketRequest m n k b)
      (later : LaterRequestExtension h.val.request R) (kept : HeldDemandsKept h.val.request R) :=
    closedSelected h.val h.property R later kept
  let advance (h : History) (R : PacketRequest m n k b)
      (later : LaterRequestExtension h.val.request R) (kept : HeldDemandsKept h.val.request R) : History :=
    ⟨(successors h R later kept).choose, (successors h R later kept).choose_spec.1⟩
  have receipt (h : History) (R : PacketRequest m n k b)
      (later : LaterRequestExtension h.val.request R) (kept : HeldDemandsKept h.val.request R) :=
    (successors h R later kept).choose_spec.2
  let supply : PacketPathSupply P.core D :=
    { History := History
      state := Subtype.val
      free_rules := fun h => h.val.family.free_rules ()
      next := advance
      requested := fun h R later kept => (receipt h R later kept).1.1
      compatible := fun h R later kept => (receipt h R later kept).1.2.1
      initial_joins := D.availability.initial_joins
      extension_joins := fun h R later kept => (receipt h R later kept).1.2.2.1
      clock_expression := fun h => h.val.family.logarithm_comparisons _
      gap_expressions := fun h => h.val.family.gap_comparisons
      same_path := fun h R later kept => (receipt h R later kept).1.2.2.2.1
      anchor := fun h R later kept => (receipt h R later kept).1.2.2.2.2.1
      lifts := fun h R later kept => (receipt h R later kept).1.2.2.2.2.2.1
      joins := fun h R later kept => (receipt h R later kept).1.2.2.2.2.2.2
      join_collars := fun h R later kept => (receipt h R later kept).2.1
      collar_window := fun h R later kept => (receipt h R later kept).2.2
      through_anchors := by
        intro R targets
        let W := (D.plan R).working
        obtain ⟨I, native, ⟨bounds⟩, _, source, familyGrowth⟩ :=
          chartFramePacket_anchorFamily_growth P R targets
        let s (q : ℕ) := chartMemberState I.family I.evaluation bounds q
        have backed (q : ℕ) : Nonempty (RetargetedChartHistory D (s q)) := by
          obtain ⟨T, req, test, retained, lift⟩ := source q
          have later : LaterRequestExtension W (D.availability.state (native q)).request := by
            rw [req]
            exact chartFramePacket_working_later P W
          refine ⟨⟨native q, later, ?_, ?_, lift.symm, ?_⟩⟩
          · rw [req]
            exact D.availability.initial_joins W
          · exact retained.trans (retainedInputTest_of_heq req test later.1 (D.plan W).refines).symm
          · intro L demand
            exact labelGrowth_on_member (familyGrowth L demand) q
        exact ⟨I, fun q => ⟨s q, Or.inl (backed q)⟩, fun _ => ⟨rfl, HEq.rfl, rfl⟩⟩ }
  refine ⟨supply, fun s cert => ⟨s, Or.inr cert⟩, ?_, fun _ _ => rfl⟩
  intro h L demand
  rcases h.property with native | extra
  · obtain ⟨cert⟩ := native
    exact cert.growth L demand
  · exact growth h.val extra L demand

/-- A retained frame state with growth on every demand of its working request.
Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:34–77,288–310`. -/
def ChartFrameGrowthState
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V) (s : PacketPathState P.core) : Prop :=
  ChartFrameRetainedState (P := P) s ∧
  ∀ L, L.Refines s.request →
    PacketLabelGrowth s.family s.evaluation L (P.data.uniform_forward_anchors.growthBound L)

/-- Exact continuation of the selected states suffices for registration with
the datum's original growth constants.
Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:34–77,288–310`. -/
theorem chartFrameGrowthSupply_of_continuation
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V)
    (continuation : ContinuationClosedAtJoins (ChartFrameGrowthState P)) :
    Hilbert16.FramePolynomial.ChartRoomAssembly.ChartFrameGrowthSupply P := by
  obtain ⟨supply, add, growth, exactState⟩ :=
    chartFramePacket_supplyOfGrowthStates P (ChartFrameGrowthState P) continuation
      (fun _ cert => cert.2)
  exact ⟨supply, fun s retained estimates => add s ⟨retained, estimates⟩,
    growth, fun s retained estimates => exactState s ⟨retained, estimates⟩⟩

#print axioms chartFrameGrowthSupply_of_continuation

end Hilbert16.InversePackets.DatumEstimates
