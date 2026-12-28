import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStoreBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse graph after finite storage -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledBatch

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}
  (S : ScheduledBatch D.chain v)

theorem transverse (h : ScheduledTransverse D w) : ScheduledTransverse S.history.endpoint (S.kept w) := by
  obtain ⟨g, an, z, last, coeff, zero, slope⟩ := h
  refine ⟨g, an, z, last, ?_, zero, slope⟩
  intro side
  exact (congrArg (fun tree => (tree.array side).coeff 0) (S.oldTrees w)).trans (coeff side)

theorem inside {x : Space (D.n + D.k)} (hx : x ∈ (S.fields 0).core.realDomain) :
    x ∈ D.field.core.realDomain := by
  have := S.pull.admissible x hx
  rwa [S.identity] at this

theorem scale {x : Space (D.n + D.k)} (hx : x ∈ (S.fields 0).core.realDomain) :
    (S.fields 0).scale x = D.field.scale x := by
  funext j
  have same := S.pull.current_scale x hx j
  rw [S.nodes, S.identity] at same
  exact same

theorem monomial (ν : FlagExponent D.m) {x : Space (D.n + D.k)} (hx : x ∈ (S.fields 0).core.realDomain) :
    (S.fields 0).monomial ν x = D.field.monomial ν x :=
  congrArg (fun z : Space D.m => Real.exp (-(∑ j, exponentCoordinates D.m ν j * z j))) (S.scale hx)

/-- The selected graph uses the width at the same physical points
as before adjoining the polynomials, with the actual intervening clock.
Source: `05-elimination.tex:233–245,264–281,387–400`. -/
theorem solve (laws : ScheduledPreparedRouteLaws source) (recipe : D.GraphRecipe)
    (h : ScheduledTransverse D w) (strict : 0 < ν) (form : ScheduledRatio r)
    (calibrated : ∀ a, (D.slots w).value (D.anchors.point a) =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a)) :
    Nonempty (ScheduledRatioGraph S.history.endpoint (S.kept w) ν r) := by
  apply (S.transverse h).solve_ratio laws (S.graph recipe) strict form
  intro a
  have adm := S.pull.anchors.admissible a
  have hit := S.pull.exact_hit a
  rw [S.identity] at hit
  change S.pull.anchors.point a = D.anchors.point (S.pull.subsequence a) at hit
  change (S.fields (S.kept w)).value (S.pull.anchors.point a) =
    r (packetOrdinaryInput (S.pull.anchors.point a)) * (S.fields 0).monomial ν (S.pull.anchors.point a)
  rw [S.oldValues w adm, S.monomial ν adm, hit, calibrated]

variable (G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r)

def composite : AnchoredPacketMap D.field D.anchors G.result.field := S.pull.comp G.chart

theorem composite_map : (S.composite G).map = G.chart.map := by
  change S.pull.map ∘ G.chart.map = G.chart.map
  rw [S.identity]
  rfl

theorem inputs (uncut : D.NoCut) :
    Tendsto (S.composite G).map G.result.sourceFilter D.sourceFilter :=
  (S.sends.tendsto_source S.pull.strictMono).comp (G.inputs (S.uncut uncut))

theorem outputs (i : Fin t) (x : Space (G.result.n + G.result.k)) (hx : x ∈ G.result.field.core.realDomain) :
    (G.result.slots (G.slot (S.output i))).value x = v i ((S.composite G).map x) := by
  rw [S.composite_map]
  exact (G.reads _ _ hx).trans (S.literal i (G.chart.admissible _ hx))

theorem equation (x : Space (G.result.n + G.result.k)) (hx : x ∈ G.result.field.core.realDomain) :
    (D.slots w).value ((S.composite G).map x) =
      r (packetOrdinaryInput ((S.composite G).map x)) * D.field.monomial ν ((S.composite G).map x) := by
  rw [S.composite_map]
  have adm := G.chart.admissible _ hx
  refine (S.oldValues w adm).symm.trans ((G.equation _ hx).trans ?_)
  exact congrArg (_ * ·) (S.monomial ν adm)

#print axioms transverse
#print axioms inside
#print axioms scale
#print axioms monomial
#print axioms solve
#print axioms composite_map
#print axioms inputs
#print axioms outputs
#print axioms equation

end Hilbert16.CleanRoom.Route.ScheduledBatch
