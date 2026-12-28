import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Reading the physical arguments on the completed graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)


def physical := X.input ∘ R.complete.map

theorem physical_source : R.result.SendsBalls p.before R.physical (X.clock ∘ R.clock) :=
  X.maps.comp R.sends R.strict

theorem physical_smooth : ∀ᶠ x in R.result.sourceFilter, AnalyticAt ℝ R.physical x := by
  filter_upwards [R.pair.uncut.source_inside, (R.sends.tendsto_source R.strict).eventually X.smooth]
    with x hx smooth
  exact smooth.comp (R.complete.analytic x hx)

/-- Every physical reading is a germ on the ordinary product.
The transverse equation and the other retained coordinates are
therefore available for differentiation after all substitutions.
Source: `05-elimination.tex:319–337,345–378,387–400`. -/
theorem physical_readings :
    ∀ᶠ x in R.result.sourceFilter, ∀ᶠ y in 𝓝 x,
      R.result.chain.rootMap.map y = p.before.chain.rootMap.map (R.physical y) ∧
      (p.before.slots w).value (R.physical y) =
        r (packetOrdinaryInput (R.complete.map y)) * monomialValue R.result.field R.pair.width y ∧
      (∀ (i : Fin p.before.n) (l : Fin D.n), i.val + 1 < p.before.n → l.val = extra + i.val →
        R.physical y (Fin.castAdd p.before.k i) = R.complete.map y (Fin.castAdd D.k l)) ∧
      (∀ i, R.physical y (Fin.natAdd p.before.n i) =
        y (Fin.natAdd R.result.n (R.complete.oldFree (X.free i)))) ∧
      ∀ i, R.result.field.scale y (R.complete.oldNode (X.node i)) =
        p.before.field.scale (R.physical y) i := by
  filter_upwards [R.pair.uncut.source_inside, (R.sends.tendsto_source R.strict).eventually X.reads]
    with x hx reads
  filter_upwards [R.result.field.core.realDomain_open.mem_nhds hx,
    (R.complete.analytic x hx).continuousAt.eventually reads] with y hy h
  have inside := R.complete.admissible y hy
  exact ⟨(R.root y hy).trans h.2.2, (h.1 w).symm.trans (R.equation y hy), X.ordinary _ inside,
    fun i => (X.free_input _ inside i).trans (R.complete.free_input y hy _),
    fun i => (R.complete.current_scale y hy _).trans (h.2.1 i)⟩

theorem physical_jets :
    ∀ᶠ x in R.result.sourceFilter, ∀ i : Fin p.before.n, i.val + 1 < p.before.n → ∀ j ≤ order,
      ‖iteratedFDeriv ℝ j (fun y =>
          R.physical y (Fin.castAdd p.before.k i) - p.input (R.pair.input y) (Fin.castAdd p.before.k i)) x‖ ≤
        monomialValue R.result.field R.pair.width x ^ target := by
  filter_upwards [R.physical_readings, R.jets] with x reads jets i earlier j hj
  let l : Fin D.n := ⟨extra + i.val, by rw [X.size]; omega⟩
  have eq : (fun y => R.physical y (Fin.castAdd p.before.k i) -
      p.input (R.pair.input y) (Fin.castAdd p.before.k i)) =ᶠ[𝓝 x]
      (fun y => R.complete.map y (Fin.castAdd D.k l) -
        p.input (R.pair.input y) (Fin.castAdd p.before.k i)) :=
    reads.mono fun y h => congrArg (· - _) (h.2.2.1 i l earlier rfl)
  rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact jets i l earlier rfl j hj

#print axioms physical_source
#print axioms physical_smooth
#print axioms physical_readings
#print axioms physical_jets

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
