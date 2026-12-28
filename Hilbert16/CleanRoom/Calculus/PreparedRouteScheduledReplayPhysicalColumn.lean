import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDerivativeMotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangentRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseDifferential
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The retained rows and transverse value of a physical variation -/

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

open ContinuousLinearMap

variable {q d : ℕ}


namespace Coordinates

theorem physical_column (member : p ∈ E.path) :
    ∀ᶠ x in R.result.sourceFilter, ∀ v,
      let u := fderiv ℝ R.physical x v
      let d := fderiv ℝ R.complete.map x v
      (∀ i, retainedRow p i → u i = d (row X i)) ∧
      fderiv ℝ (p.before.slots w).value (R.physical x) u = d (Fin.castAdd D.k X.axis) ∧
      (ScheduledFrozen R.result v → ScheduledFrozen p.before u) := by
  have old := E.chain.earlier_uncut R.pair.center p member
  filter_upwards [tangent_eq (R := R), R.pair.uncut.source_inside,
    (R.sends.tendsto_source R.strict).eventually (X.differential old),
    R.physical_readings] with x h hx read germ v
  let d := fderiv ℝ R.complete.map x v
  obtain ⟨axis, ord, free⟩ := read d
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [h.2]
    induction i using Fin.addCases with
    | left j =>
      rw [row, selectIndex, Fin.addCases_left]
      exact ord j _ (hi j rfl) rfl
    | right j =>
      rw [row, selectIndex, Fin.addCases_right]
      exact free j
  · rw [h.2]
    exact axis
  · intro fixed i
    let j := p.before.oldFree i
    let I : Space (p.before.n+p.before.k) →L[ℝ] ℝ := .proj (Fin.natAdd p.before.n j)
    let L : Space (R.result.n+R.result.k) →L[ℝ] ℝ :=
      .proj (Fin.natAdd R.result.n (R.complete.oldFree (X.free j)))
    have eq : I ∘ R.physical =ᶠ[𝓝 x] L := germ.mono fun _ g => g.2.2.2.1 j
    have diff := (I.hasFDerivAt.comp x h.1.hasFDerivAt).fderiv.symm.trans
      (eq.fderiv_eq.trans L.hasFDerivAt.fderiv)
    refine (congrArg (fun A : Space (R.result.n+R.result.k) →L[ℝ] ℝ => A v) diff).trans ?_
    obtain ⟨a, ha⟩ := frozen_indices (R := R) member i
    change v (Fin.natAdd R.result.n (R.complete.oldFree (X.free (p.before.oldFree i)))) = 0
    rw [← ha]
    exact fixed a

end Coordinates

#print axioms Coordinates.physical_column

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
