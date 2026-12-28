import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.MatchedRoomHistory
import Hilbert16.CleanRoom.Tools.RetestAlongHistory
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
/-! # Exact preimage restrictions and synchronized selections in a retest -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source}

open private Hilbert16.CleanRoom.Retention.narrow from Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing

/-- The preimage of the old cut suffices, without requiring the same
literal room on the independently retested chart. -/
theorem replayAlong_narrow (replay : ReplayAlongHistory E)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point a ∈ productSet U W) :
    ReplayAlongHistory (E.narrowTo U W cut points) := by
  intro J g s u v prim hu hv tick corrected
  let E' := E.narrowTo U W cut points
  have h : E.Earlier E' := E.history.narrow_earlier U W cut points
  have clock : E.indexAt E' h = id := by
    funext a
    apply E.history.strict.injective
    exact congrFun (Endpoint.ancestor_clock h).2 a
  obtain ⟨Tag,M,K,N,d,G,c,Y,B,H,first,p,w,hw,ins,chron,hit,keep,cuts,kept⟩ :=
    replay.prefix h g s u v prim hu hv tick corrected
  rw [clock, Function.id_comp] at chron
  simp only [clock, id_eq] at hit
  let D := H.endpoint
  let V := D.field.core.ordinaryDomain ∩ (fun x : Space D.n => x ∘ p.ordinary) ⁻¹' U
  let S := D.field.core.freeDomain ∩ (fun x : Space D.k => x ∘ p.free) ⁻¹' W
  obtain ⟨inside,ord,free,refined,newCut⟩ := p.narrow_rooms_exact hit (cut.choose 0) points
  let D' := D.narrowTo V S newCut refined
  let out := p.narrow cut newCut points refined
  have outChron := p.chronological_narrow cut newCut points refined chron ord free
  refine D'.reached _ ⟨(D.first_narrowTo V S newCut refined).trans first,out,w,hw,
    ⟨ins.1,ins.2.1,ins.2.2.1,ins.2.2.2⟩,outChron,hit,keep,?_,
    kept.snoc_other (H.narrow_earlier V S newCut refined) (H.narrow_instructions V S newCut refined)
      (fun h => by cases h) rfl rfl⟩
  change H.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ W) ∧
    ∀ x ∈ D.field.core.freeDomain, x ∘ p.free ∈ W → x ∈ S
  refine ⟨H.chain.cutsAdmit_mono cuts (fun x hx => ?_), fun x hx hx' => ⟨hx,hx'⟩⟩
  let y : Space (E.n + E.k) := Fin.append E.b (x ∘ p.free)
  have here : y ∈ productSet U W := ⟨by simpa only [y, Fin.append_left] using (cut.choose 0).2.1,
    by change (fun j => y (Fin.natAdd E.n j)) ∈ W; rw [show (fun j => y (Fin.natAdd E.n j)) = x ∘ p.free from funext fun _ => Fin.append_right _ _ _]; exact hx⟩
  have old := ((E.field.core.real_domain_product y).mp ((cut.choose 0).2.2.2 here)).2
  rwa [show (fun j => y (Fin.natAdd E.n j)) = x ∘ p.free from funext fun _ => Fin.append_right _ _ _] at old

/-- An old selection is replayed by an identity selection of the
already chosen matched tail. -/
theorem replayAlong_select (replay : ReplayAlongHistory E) (t : ℕ → ℕ) (ht : StrictMono t) :
    ReplayAlongHistory (E.selectAnchors t ht) := by
  intro J g s u v prim hu hv tick corrected
  let E' := E.selectAnchors t ht
  have h : E.Earlier E' := E.history.subsequence_earlier t ht
  have clock : E.indexAt E' h = t := by
    funext a
    apply E.history.strict.injective
    exact congrFun (Endpoint.ancestor_clock h).2 a
  obtain ⟨Tag,M,K,N,d,G,c,Y,B,H,first,p,w,hw,ins,chron,hit,keep,cuts,kept⟩ :=
    replay.prefix h g s u v prim hu hv tick corrected
  rw [clock] at chron hit
  let D := H.endpoint
  let D' := D.selectAnchors id strictMono_id
  let out := p.selectAnchors ht strictMono_id
  have now := p.chronological_selectAnchors ht strictMono_id chron (hv.comp hw)
    (Eventually.of_forall fun _ => rfl)
  exact D'.reached _ ⟨(D.first_selectAnchors id strictMono_id).trans first,out,w,hw,
    ⟨ins.1,ins.2.1,ins.2.2.1,ins.2.2.2⟩,now,hit,keep,cuts,
    kept.snoc_other (H.subsequence_earlier id strictMono_id) (H.subsequence_instructions id strictMono_id)
      (fun h => by cases h) rfl rfl⟩

#print axioms replayAlong_narrow
#print axioms replayAlong_select

end Hilbert16.CleanRoom
