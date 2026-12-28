import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWordCoefficients
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # Formal vanishing of words containing an inserted direction -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D}
  {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}

/-- For a previously passive direction the entire array of a mixed
derivative vanishes. Use separation on the actual tail of the reading.
Source: `04-calculus.tex:1121–1137`. -/
theorem SameStage.inserted_word_zero (same : p.SameStage sub compare)
    (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (w : List (Fin (D.n + D.k))) (fresh : ∃ i ∈ w, i ∉ range p.position)
    (W : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots ((p.raise f).jet w))) :
    (W.next.fields W.slot).core.tree.array.IsZero := by
  let Q := W.next.fields W.slot
  let Z : PacketRegimeWitness Q.core :=
    packetRestriction_regime_tail (W.next.ready.2.2.1 W.slot) W.next.regime 0
      (fun a => (W.next.ready.2.2.2 W.slot).symm.subset (W.next.regime.admissible a))
  have points (a : ℕ) : Z.point a = D.anchors.point (W.storedMap.subsequence a) := W.next.anchors a
  obtain ⟨r, hr, room⟩ := same.room
  apply array_zero_of_ordinary_samples Q Z
  filter_upwards [ball_mem_nhds D.b hr, Q.core.ordinaryDomain_open.mem_nhds Q.core.ordinary_contains]
    with t ht ht'
  filter_upwards [W.storedMap.strictMono.tendsto_atTop.eventually room] with a ha
  let x := Fin.append t (packetFreeInput (Z.point a))
  have hx : x ∈ Q.core.realDomain := by
    apply (Q.core.real_domain_product _).mpr
    simp only [x, packetFreeInput, Fin.append_left, Fin.append_right]
    exact ⟨ht', ((Q.core.real_domain_product _).mp (Z.admissible a)).2⟩
  have ordinary : D.field.ordinaryInput x = t := funext fun _ => Fin.append_left _ _ _
  have free : D.field.freeInput x = D.field.freeInput (D.anchors.point (W.storedMap.subsequence a)) := by
    rw [← points]
    exact funext fun _ => Fin.append_right _ _ _
  have common := ha x (ordinary.symm ▸ mem_ball.mp ht) free
  have formula : value D.slots ((p.raise f).jet w) = ambientJet w (value D.slots (p.raise f)) :=
    (p.raise f).jet_eval w _ _
  change (W.next.fields W.slot).value x = 0
  rw [W.value_on_result hx, formula]
  exact (p.word_inserted (p.formula_germ common f) w fresh).self_of_nhds

#print axioms SameStage.inserted_word_zero

end Hilbert16.CleanRoom.ScheduledPreparedRetention
