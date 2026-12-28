import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.MatchedRoomHistory
import Hilbert16.CleanRoom.Tools.RetestAlongFormal
import Hilbert16.CleanRoom.Tools.RetestAlongHistory
import Hilbert16.CleanRoom.Tools.RetestAlongProof
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestFormulaInduction
import Hilbert16.CleanRoom.Tools.RetestImplicitTransition
import Hilbert16.CleanRoom.Tools.RetestSolvedStage
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
/-! # The finite retest whose corrections keep the added inputs

The replay of a finite recipe along a matching corrects retained inputs
only: at each replayed correction the shift is the lift of the old
offset, which vanishes on the added ordinary block and on the free inputs
outside the old ones, and a reselection of the whole recipe selects the
same anchors on both sides of a correction. Hence every retest which comes from
the replay of the history keeps the added inputs at every correction of
the new chart.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:383–401,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The retest of a chart along a matching, whose corrections keep the
added inputs of the anchors. -/
def RetestAlongStages (E J : Endpoint source) (g : Retention E.first J) : Prop :=
  ∀ (s u v : ℕ → ℕ), g.Primitive s → StrictMono u → StrictMono v → (∀ a, J.index (u a) = E.index (v a)) →
    FloorPlan.correctedAt (V := E) g v u →
    ∀ r : ℕ → ℝ, (∀ a, 0 < r a) → Tendsto r atTop (𝓝 0) → AddedRoomAlong E J g u v r →
      g.PrimitiveRetestReceipt ∧ Reached source fun D => D.first = J ∧
        ∃ (p : Retention E D) (anchors w : ℕ → ℕ), StrictMono w ∧ p.sameInsertion g ∧ p.chronological anchors ∧
          p.KeepsAddedAt J (u ∘ w) ∧ p.AddedPowerRoom r ∧ p.CorrectionsKeepAdded

/-- Forgetting the corrections gives the retest along the matching. -/
theorem RetestAlongStages.toRetestAlong {E J : Endpoint source} {g : Retention E.first J}
    (h : RetestAlongStages E J g) : RetestAlong E J g := by
  intro s u v prim hu hv clock corrected r pos limit initial
  obtain ⟨receipt,out⟩ := h s u v prim hu hv clock corrected r pos limit initial
  refine ⟨receipt,?_⟩
  obtain ⟨Tag,M,K,N,d,G,c,Y,B,H,first,p,anchors,w,hw,ins,chron,keep,room,_⟩ := out
  exact H.endpoint.reached _ ⟨first,p,anchors,w,hw,ins,chron,keep,room⟩

/-- The replay of the history gives the retest with its corrections. -/
theorem retestAlongStages_of_replayAlongHistory {E J : Endpoint source} (g : Retention E.first J)
    (replay : ReplayAlongHistory E) : RetestAlongStages E J g := by
  intro s u v prim hu hv clock corrected r pos limit initial
  refine ⟨prim.receipt,?_⟩
  obtain ⟨Tag,M,K,N,d,G,c,Y,B,H,first,p,w,hw,ins,chron,hit,keep,cuts,kept⟩ :=
    replay J g s u v prim hu hv clock corrected
  exact H.endpoint.reached _ ⟨first,p,v ∘ w,w,hw,ins,chron,keep,
    H.chain.addedPowerRoom_of_matched first ins clock hw chron.1 keep limit pos initial cuts,kept⟩

theorem retestAlongStages_of_steps (steps : ReplayAlongSteps source) (E J : Endpoint source)
    (g : Retention E.first J) : RetestAlongStages E J g :=
  retestAlongStages_of_replayAlongHistory g (replayAlongHistory_of_steps steps E)

/-- The retest with its corrections from the comparison of the actual
regular squares. -/
theorem retestAlongStages_of_implicitTransition (calculus : Packages.FormulaPacketClosure source)
    (implicit : RetainedImplicitTransition source) (E J : Endpoint source) (g : Retention E.first J) :
    RetestAlongStages E J g :=
  retestAlongStages_of_steps (replayAlongSteps_of_formal calculus
    (retainedFormulaSeries_of_leaves fun _ _ _ _ chron => chron.formulaSeriesLeaves_of_implicit implicit)
    implicit.scalar) E J g

/-- The retest with its corrections from the pure selected graph arrays. -/
theorem retestAlongStages_of_pureSelectedGraphArrays (calculus : Packages.FormulaPacketClosure source)
    (libraries : PureSelectedGraphArrays source) (E J : Endpoint source) (g : Retention E.first J) :
    RetestAlongStages E J g :=
  retestAlongStages_of_implicitTransition calculus libraries.transition E J g

#print axioms RetestAlongStages.toRetestAlong
#print axioms retestAlongStages_of_replayAlongHistory
#print axioms retestAlongStages_of_steps
#print axioms retestAlongStages_of_implicitTransition
#print axioms retestAlongStages_of_pureSelectedGraphArrays

end Hilbert16.CleanRoom
