import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCharges
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPlan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStorageNames
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStoragePair
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Chronological replay through a positive storage step -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCanReplay

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open PacketFormula

variable (used : ∀ l : ℕ, Set (Space l))

/-- The order and power requirements of a formula are imposed at
its own preceding position. The new storage restrictions leave the
extra coordinates unchanged on the common selection of samples.
Source: `05-elimination.tex:264–281,307–332`. -/
theorem absorb (formation : ScheduledPreparedFormationOn source)
    (D : ScheduledPreparedEndpoint source)
    (f : PacketFormula (D.d + 1) D.n D.m D.k) (valid : Stage.wellFormed D.slots D.anchors f)
    (read : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots f))
    (pos : (read.next.fields read.slot).Positive) (listed : f.Monomials ⊆ used D.m) :
    ScheduledCanReplay D (D.chain.absorb f valid read pos).endpoint id read.storedMap.subsequence used := by
  intro B requested
  obtain ⟨budget, store⟩ := ScheduledReplayPair.store (D := D) formation B f valid read pos requested
  refine ⟨max budget requested, ?_⟩
  intro E R extra t ht tick ready
  obtain ⟨legal, out, stored, estimates, _⟩ :=
    store R (used D.m) t ht tick (ready.bounds.mono (le_max_left _ _) (union_subset listed (Subset.refl _)))
  let S : ScheduledStoragePair R f := ⟨valid, read, pos, legal, out, stored, t, ht, tick⟩
  have graph : S.result.GraphRecipe := by
    simp only [ScheduledStoragePair.result, ScheduledPreparedEndpoint.GraphRecipe, ScheduledPreparedEndpoint.path,
      ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
    exact ⟨ready.graph, True.intro⟩
  refine ⟨S.result, S.after,
    ⟨⟨ready.size, ready.shift, graph, S.names ready.names, estimates⟩⟩, ⟨{
      pull := out.storedMap.toRealPacketMap
      clock := out.storedMap.subsequence
      strict := out.storedMap.strictMono
      indices := rfl
      initial := rfl
      index := rfl
      root := rfl
      count := rfl
      scale := rfl
      width := HEq.rfl
      free := HEq.rfl
      fixed := fun h => E.chain.fixedFreeAlong_comp (v := id) (t := out.storedMap.subsequence) h out.storedMap.strictMono
      maps := S.sends
      node := fun _ => rfl
      original := fun _ => rfl
      samples := ?_
      extra_input := ?_
      extra_sample := ?_
      prior := fun p hp => List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      charges := fun _ h =>
        h.append (E := S.result) (i := .absorb (R.lift f)) (f := out.storedMap.map)
          (hs := out.storedMap.strictMono) rfl
          (ChargedAt.store (ready.names.lift_moderate formation ready.bounds f listed))
      transfer := ?_
    }⟩⟩
  · intro a i j eq
    change Fin E.k at j
    obtain rfl : i = j := Fin.ext eq
    exact congrFun (out.storedMap.exact_hit a) _
  · intro x i j eq _
    change Fin E.n at j
    obtain rfl : i = j := Fin.ext eq
    rfl
  · intro a i j eq _
    change Fin E.n at j
    obtain rfl : i = j := Fin.ext eq
    exact congrFun (out.storedMap.exact_hit a) _
  · intro g h prior j a le
    have old := prior j a (le.trans (le_max_right _ _))
    exact ⟨ScheduledPreparedChain.transfer_comparison (H := E.chain) (J := S.result.chain)
        S.sends out.storedMap.strictMono S.uncut R.positive S.width
        (Eventually.of_forall fun _ => ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩) old.1,
      ScheduledPreparedChain.transfer_growth (H := E.chain) (J := S.result.chain)
        S.sends out.storedMap.strictMono S.uncut R.positive S.width
        (Eventually.of_forall fun _ => EventuallyEq.rfl) old.2⟩

#print axioms absorb

end Hilbert16.CleanRoom.Route.ScheduledCanReplay
