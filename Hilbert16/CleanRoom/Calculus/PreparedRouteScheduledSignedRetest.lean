import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNormalizedWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZeroLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The independent words of a retested positive history -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub : ℕ → ℕ} {compare : SlotComparison source}

/-- Signed comparisons for the actual stored operand and every
independent derivative of its leading normalization. -/
structure SignedSlot (i : Fin (E.d + 1)) : Prop extends p.LeadingComparison i where
  words : p.SignedWords (.base i) (.base (p.slot i))
  division : ∀ ν : FlagExponent E.m, FirstPairedExponent (E.slots i).core ν →
    p.SignedWords (.mul (.base i) (.monomial (-exponentCoordinates E.m ν)))
      (.mul (.base (p.slot i)) (.monomial (-exponentCoordinates D.m (raiseExponent p.node ν))))

variable {p} in
theorem SameStage.signed_slot {before : Fin (E.d + 1) → Prop} (h : p.SameStage sub before)
    (formation : Route.ScheduledPreparedFormationOn source) (i : Fin (E.d + 1)) :
    p.SignedSlot i := by
  let base : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots (.base i)) :=
    ⟨ScheduledPreparedState.initial E.chain.rawReady, i, fun _ _ => rfl⟩
  refine ⟨⟨h.zero_coefficients i, h.array_zero_iff i, h.leading formation i⟩,
    h.signed_words formation (.base i) trivial base (E.chain.solverReady.2.1 i), ?_⟩
  intro ν first
  obtain ⟨read, pos, _⟩ := formation.leading_read E i ν first
  exact h.divided_words formation (.base i) trivial [] ν read pos

variable {p} in
/-- Each prefix uses its original selected fields, including those
obtained by regular implicit solution. Source: `04-calculus.tex:1121–1133`. -/
theorem Chronological.signed (paired : p.Chronological sub compare)
    (formation : Route.ScheduledPreparedFormationOn source) :
    p.Chronological sub (fun _ _ g => g.SignedSlot) :=
  paired.of_stage_comparison fun _ _ _ _ stage => stage.signed_slot formation

/-- All prefix comparisons and suffix derivatives use one common
radius and one threshold before any word is prescribed. The comparison
of signed terms is taken at each prefix's independent coordinates,
before substitution of its suffix.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:233–269,410–435`. -/
theorem signed_retest (paired : p.Chronological sub compare)
    (formation : Route.ScheduledPreparedFormationOn source) (uncut : E.NoCut) :
    p.SameStage sub p.SignedSlot ∧
    ∃ (skip N : ℕ) (r : ℝ), skip ≤ 1 ∧ (skip = 1 → D.instructions[0]? = some .select) ∧
      0 < r ∧ (∀ a ≥ N, p.WordRoom a r) ∧
        List.Forall₂ (p.PositionWords sub (fun _ _ g => g.SignedSlot) N r) E.path (D.path.drop skip) :=
  ⟨(paired.signed formation).1, p.chronological_words (paired.signed formation) uncut⟩

#print axioms SameStage.signed_slot
#print axioms Chronological.signed
#print axioms signed_retest

end Hilbert16.CleanRoom.ScheduledPreparedRetention
