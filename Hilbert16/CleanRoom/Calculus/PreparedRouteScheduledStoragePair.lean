import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStoredFormula
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # The pair of products after storing a center expression and its lift -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

/-- A store at a matched pair of positions. The old clock is
read through the remaining part of the center calculation.
Source: `05-elimination.tex:254–269,307–332`. -/
structure ScheduledStoragePair (R : ScheduledReplayPair D E)
    (f : PacketFormula (D.d + 1) D.n D.m D.k) where
  valid : Stage.wellFormed D.slots D.anchors f
  read : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots f)
  positive : (read.next.fields read.slot).Positive
  legal : Stage.wellFormed E.slots E.anchors (R.lift f)
  out : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots (R.lift f))
  stored : (out.next.fields out.slot).Positive
  next : ℕ → ℕ
  strict : StrictMono next
  clock : R.clock = read.storedMap.subsequence ∘ next

namespace ScheduledStoragePair

variable {R : ScheduledReplayPair D E} {f : PacketFormula (D.d + 1) D.n D.m D.k}
  (S : ScheduledStoragePair R f)

def old := (D.chain.absorb f S.valid S.read S.positive).endpoint
def result := (E.chain.absorb (R.lift f) S.legal S.out S.stored).endpoint

theorem center : S.old.NoCut := by
  simp only [old, ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
    ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨R.center, True.intro⟩

theorem uncut : S.result.NoCut := by
  simp only [result, ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
    ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨R.uncut, True.intro⟩

theorem sends : S.result.SendsBalls E id S.out.storedMap.subsequence := by
  intro ε pos
  refine ⟨ε, pos, Eventually.of_forall fun a => ?_⟩
  have eq : S.out.storedMap.anchors.point a = E.anchors.point (S.out.storedMap.subsequence a) :=
    S.out.storedMap.exact_hit a
  change MapsTo id (Metric.ball (S.out.storedMap.anchors.point a) ε ∩
    frozenSlice E.oldFree S.out.storedMap.anchors.point a) (E.sourceBall ε (S.out.storedMap.subsequence a))
  intro x hx
  exact ⟨by rw [eq] at hx; exact hx.1, fun i => (hx.2 i).trans (congrFun eq _)⟩

theorem maps : S.result.SendsBalls S.old R.input (S.next ∘ S.out.storedMap.subsequence) := by
  intro ε pos
  obtain ⟨δ, hδ, controls⟩ := R.maps.comp S.sends S.out.storedMap.strictMono ε pos
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [controls] with a h x hx
  have inside := h hx
  let j := S.next (S.out.storedMap.subsequence a)
  have eq : S.old.anchors.point j = D.anchors.point ((R.clock ∘ S.out.storedMap.subsequence) a) := by
    rw [S.clock]
    exact S.read.storedMap.exact_hit j
  change R.input x ∈ S.old.sourceBall ε j
  refine ⟨?_, fun i => (inside.2 i).trans (congrFun eq _).symm⟩
  rw [eq]
  exact inside.1

def after : ScheduledReplayPair S.old S.result where
  ordinary := R.ordinary
  free := R.free
  base := R.base
  clock := S.next ∘ S.out.storedMap.subsequence
  strict := S.strict.comp S.out.storedMap.strictMono
  maps := S.maps
  center := S.center
  uncut := S.uncut
  width := R.width
  positive := R.positive
  slots := Fin.snoc (fun i => (R.slots i).map Fin.castSucc id id id) (.base (Fin.last (E.d + 1)))
  powers := fun γ => (R.powers γ).map Fin.castSucc id id id

theorem last_slot : S.after.slots (Fin.last (D.d + 1)) = .base (Fin.last (E.d + 1)) := by
  change Fin.snoc (α := fun _ => PacketFormula (E.d + 1 + 1) E.n E.m E.k)
    (fun i => (R.slots i).map Fin.castSucc id id id) (.base (Fin.last (E.d + 1)) : PacketFormula (E.d + 1 + 1) E.n E.m E.k)
    (Fin.last (D.d + 1)) = _
  rw [Fin.snoc_last]
  rfl

theorem previous_slot (i : Fin (D.d + 1)) :
    S.after.slots i.castSucc = (R.slots i).map Fin.castSucc id id id := by
  change Fin.snoc (α := fun _ => PacketFormula (E.d + 1 + 1) E.n E.m E.k)
    (fun i => (R.slots i).map Fin.castSucc id id id) (.base (Fin.last (E.d + 1)) : PacketFormula (E.d + 1 + 1) E.n E.m E.k) i.castSucc = _
  rw [Fin.snoc_castSucc]

theorem width : ∀ᶠ x in S.result.sourceFilter,
    monomialValue E.field R.width x = monomialValue S.result.field R.width x := by
  filter_upwards [S.uncut.source_inside] with x hx
  have same : S.result.field.scale x = E.field.scale x :=
    funext fun j => S.out.storedMap.current_scale x hx j
  exact congrArg (fun z : Space E.m => Real.exp (-(∑ j, R.width j * z j))) same.symm

#print axioms center
#print axioms uncut
#print axioms sends
#print axioms maps
#print axioms after
#print axioms last_slot
#print axioms previous_slot
#print axioms width

end ScheduledStoragePair
end Hilbert16.CleanRoom.Route
