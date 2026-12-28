import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionNumber
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetainedCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Transport of the denominator list through a chronological retest -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ChargedSince

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

private theorem extended {m l n r : ℕ} (a : m = n) (b : l = r)
    {e : Fin m ↪o Fin l} {f : Fin n ↪o Fin r} (eq : HEq e f)
    (β : Space n) : ∃ γ : Space m, HEq γ β ∧
      HEq (extendScaleCoefficient e γ) (extendScaleCoefficient f β) := by
  subst n r
  obtain rfl := eq_of_heq eq
  exact ⟨β, HEq.rfl, HEq.rfl⟩

private theorem length_eq {p : ScheduledPreparedPosition source (E.n+E.k)}
    (hp : p ∈ E.path) : p.before.m = E.m := by
  obtain ⟨_, _, _, _, start, _⟩ := E.chain.suffix_map p hp
  have eq := p.before.chain.initial_signature
  rw [start] at eq
  exact eq.1.symm.trans E.chain.initial_signature.1

variable {p : ScheduledPreparedRetention D E} {s : ℕ → ℕ}
  {compare : ScheduledPreparedRetention.SlotComparison source} {start : ℕ} {β : Space D.m}

/-- The new clock may include a preliminary selection. The
index at which denominator bounds start shifts by exactly that
selection, so earlier uncharged operations stay earlier.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:264–281,436–461,649–673`. -/
theorem paired (paid : ChargedSince D start β) (old : D.NoCut) (good : E.NoCut)
    {skip : ℕ}
    (pairs : List.Forall₂ (fun d e => p.PositionMatch s d e compare) D.path (E.path.drop skip)) :
    ChargedSince E (start+skip) (extendScaleCoefficient p.node β) := by
  intro e he after
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  have newer := ScheduledPositions.index (E := E) hj
  have once : (E.path.drop skip)[j-skip]? = some e := by
    rw [List.getElem?_drop, show skip + (j-skip) = j by omega]
    exact hj
  obtain ⟨d, idx, g, t, same, ins, action, _⟩ := ScheduledPositions.matching_right pairs once
  have hd : d ∈ D.path := List.mem_iff_getElem?.mpr ⟨_, idx⟩
  have earlier := ScheduledPositions.index (E := D) idx
  obtain ⟨γ, eq, up⟩ := extended (length_eq hd) (length_eq he) ins.1 β
  have before := paid.change eq.symm d hd (by omega)
  have cost := ChargedAt.retained g same action (D.chain.earlier_uncut old d hd)
    (E.chain.earlier_uncut good e he) before
  intro δ member neg
  obtain ⟨b, hb, bound⟩ := cost δ member neg
  exact ⟨b, hb.trans up, bound⟩

theorem retest (paid : ChargedSince D start β) (old : D.NoCut)
    (whole : p.Chronological s compare) :
    ∃ skip, skip ≤ 1 ∧ ChargedSince E (start+skip) (extendScaleCoefficient p.node β) := by
  obtain ⟨skip, le, _, pairs⟩ := whole.2.2
  exact ⟨skip, le, paid.paired old (whole.noCut old) pairs⟩

#print axioms paired
#print axioms retest

end Hilbert16.CleanRoom.Route.ChargedSince
