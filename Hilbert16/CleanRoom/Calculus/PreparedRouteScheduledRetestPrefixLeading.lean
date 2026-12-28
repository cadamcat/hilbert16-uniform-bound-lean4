import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZeroLimits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Leading terms and vanishing at every matched position -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D}
  {sub : ℕ → ℕ} {before after : SlotComparison source}

/-- The current and each earlier pair can use its own matched room to
verify a new comparison of its slots. Keep every selected input and clock.
Source: `04-calculus.tex:1121–1137`; `05-elimination.tex:254–269,410–435`. -/
theorem Chronological.of_stage_comparison (prior : p.Chronological sub before)
    (imp : ∀ (U W : ScheduledPreparedEndpoint source) (g : ScheduledPreparedRetention U W)
      (s : ℕ → ℕ), g.SameStage s (before U W g) → ∀ i, after U W g i) :
    p.Chronological sub after := by
  obtain ⟨stage, passive, skip, bound, selected, matched⟩ := prior
  refine ⟨⟨stage.strict, stage.anchors, stage.clock, stage.common,
    imp E D p sub stage⟩, passive, skip, bound, selected, ?_⟩
  apply matched.imp
  intro old new pair
  obtain ⟨g, seq, stage, slots, instruction, clock, deep, inputs⟩ := pair
  exact ⟨g, seq, ⟨stage.strict, stage.anchors, stage.clock, stage.common,
    imp old.before new.before g seq stage⟩, slots, instruction, clock, deep, inputs⟩

/-- The selected reference carries both ordinary limiting germs and
the entire leading term in the retained variables.
Source: `04-calculus.tex:1121–1137`; `05-elimination.tex:687–705`. -/
structure LeadingComparison (p : ScheduledPreparedRetention E D) (i : Fin (E.d + 1)) : Prop where
  limits : p.zeroCoefficients i
  vanishing : (D.slots (p.slot i)).core.tree.array.IsZero ↔ (E.slots i).core.tree.array.IsZero
  first : ∀ ν : FlagExponent E.m, FirstPairedExponent (E.slots i).core ν →
    FirstPairedExponent (D.slots (p.slot i)).core (raiseExponent p.node ν) ∧
      ∀ side, ((D.slots (p.slot i)).core.tree.array side).coeff (raiseExponent p.node ν) =
        p.coefficientPullback (((E.slots i).core.tree.array side).coeff ν)

/-- Obtain the leading comparison simultaneously at every matched
prefix by normalizing each field in its own pair of charts. -/
theorem Chronological.leading (prior : p.Chronological sub before)
    (formation : Route.ScheduledPreparedFormationOn source) :
    p.Chronological sub (fun _ _ g => g.LeadingComparison) :=
  prior.of_stage_comparison fun _ _ _ _ stage i =>
    ⟨stage.zero_coefficients i, stage.array_zero_iff i, stage.leading formation i⟩

#print axioms Chronological.of_stage_comparison
#print axioms Chronological.leading

end Hilbert16.CleanRoom.ScheduledPreparedRetention
