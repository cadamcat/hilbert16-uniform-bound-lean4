import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.OrdinaryStoreList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreExtend
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The initial ordinary stores before a floor has been chosen

Store the ordinary inputs in the scalar prefix. This construction
uses only the ordinary field calculus, so it remains valid at a
chart with no strict monomial yet selected.
Source: `05-elimination.tex:48–58,84–98,254–269,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The stores have the identity input map and exact hits, keep all
old arrays, and expose every requested ordinary input as a slot. -/
theorem store_ordinary_inputs_with_list (U : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source) :
    ∀ t ≤ U.n,
      ∃ (Y : Fin (U.d+t+1) → RealPacketField U.Tag U.F U.n U.b)
        (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B)
        (C : Segment U U H.endpoint),
        C.Plain ∧ C.Hits ∧ C.input = id ∧
        (∀ q ∈ C.changes, ∃ (d l : ℕ) (f : PacketFormula d l U.m U.k), q = .store f) ∧
        (∀ j : Fin U.n, j.val < t → C.earlier.Stores (.ordinary j)) ∧
        (∀ i : Fin (U.d+1), (Y (Fin.castLE (by omega : U.d+1 ≤ U.d+t+1) i)).core.tree.array =
          (U.slots i).core.tree.array) ∧
        C.changes.length = t ∧ C.literalFactors = [] ∧
        ∀ j : Fin U.n, j.val < t → C.changes[j.val]? = some
          (.store (.ordinary j : PacketFormula (U.d+j.val+1) U.n U.m U.k)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨U.slots,U.anchors,U.history,Segment.identity U,⟨rfl,rfl⟩,Segment.identity_hits U,
      Segment.identity_input U,by simp [Segment.identity],fun _ h => (Nat.not_lt_zero _ h).elim,fun _ => rfl,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    intro ht
    obtain ⟨Y,B,H,C,plain,hits,input,stores,read,arrays,length,literal,list⟩ := ih (by omega)
    let j : Fin U.n := ⟨t,ht⟩
    let f : PacketFormula (U.d+t+1) U.n U.m U.k := .ordinary j
    obtain ⟨ok,pos,stored,hread⟩ := H.endpoint.store_ordinary (calculus.1 H.endpoint).1 j
    let S := H.storeSegment f trivial ok pos stored
    let H' := H.absorb f trivial ok pos stored
    have same := H.storeSegment_input f trivial ok pos stored
    have plainS := H.storeSegment_plain f trivial ok pos stored
    have newInput : (C.extend S).input = id := by
      rw [Segment.extend_input,← plainS.input,input,same,Function.comp_id]
    refine ⟨_,_,H',C.extend S,plain,hits.extend (H.storeSegment_hits f trivial ok pos stored) plainS,
      newInput,?_,?_,?_,?_,?_,?_⟩
    · intro q hq
      rw [Segment.extend_changes] at hq
      rcases List.mem_append.mp hq with prior | last
      · exact stores q prior
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp last
        obtain rfl : g = .store f := List.mem_singleton.mp hg
        have cast : Change.cast C.sameFlag.symm C.sameFree.symm (.store f) = .store f := rfl
        exact ⟨_,_,f,cast⟩
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | last
      · exact (read l lt).extend S.earlier
      · obtain rfl : l = j := Fin.ext last
        obtain ⟨a,ha⟩ := hread
        refine ⟨a,fun x hx => (ha x hx).trans ?_⟩
        have old : H.endpoint.inputAt H'.endpoint S.earlier = id := H.absorb_inputAt f trivial ok pos stored S.earlier
        change H.endpoint.inputAt H'.endpoint S.earlier x (Fin.castAdd U.k j) =
          U.inputAt H'.endpoint (C.extend S).earlier x (Fin.castAdd U.k j)
        have map : U.inputAt H'.endpoint (C.extend S).earlier = id :=
          (show (C.extend S).Plain by exact plain).input.symm.trans newInput
        rw [old,map]
    · intro i
      let a := Fin.castLE (by omega : U.d+1 ≤ U.d+t+1) i
      have eq : Fin.castLE (by omega : U.d+1 ≤ U.d+(t+1)+1) i = a.castSucc := Fin.ext rfl
      rw [eq]
      change ((Stage.store Y B f ok stored a.castSucc).core.tree.array) = _
      simp only [Stage.store,Stage.cut,Stage.stored,Fin.snoc_castSucc,recutField]
      exact arrays i
    · rw [Segment.extend_changes,List.length_append,List.length_map,length]
      rfl
    · rw [Segment.literalFactors,Segment.extend_changes,List.flatMap_append,List.flatMap_append]
      change C.literalFactors ++ _ = _
      rw [literal]
      change [] ++ _ = []
      rw [show (Change.cast C.sameFlag.symm C.sameFree.symm : Change H.endpoint.m H.endpoint.k → Change U.m U.k) = id from funext fun _ => rfl,List.map_id]
      change [] ++ [Instruction.absorb f].flatMap (Instruction.literalExponents U.m) = []
      simp [Instruction.literalExponents,f,PacketFormula.literalExponents]
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | last
      · rw [Segment.extend_getElem? C S (by omega : l.val < C.changes.length)]
        exact list l lt
      · obtain rfl : l = j := Fin.ext last
        rw [Segment.extend_changes,List.getElem?_append_right (by rw [length]),length,Nat.sub_self]
        rfl

#print axioms store_ordinary_inputs_with_list

end Hilbert16.CleanRoom.Endpoint
