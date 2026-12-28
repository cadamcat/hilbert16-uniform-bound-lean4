import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.Retest.PrefixSupport
/-! # Admission after a front of selections and cuts

A calculation whose start segment consists only of selections and product cuts
keeps the structural index of every later change. A later first promotion keeps
its residual chain when the start segment retains no more nodes and free inputs
than the original start, on the same flag.
Source: `05-elimination.tex:100–131,233–269,295–314`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Change

theorem cast_eq_promotion {M K M' K' l count : ℕ} (hm : M = M') (hk : K = K') {c : Change M K}
    {b₀ : Space l} {p' : Promotion l M' K'} {v' : Option (PacketFormula count (l+1) M' K')}
    (h : c.cast hm hk = .promotion count b₀ p' v') :
    ∃ (p : Promotion l M K) (v : Option (PacketFormula count (l+1) M K)),
      c = .promotion count b₀ p v ∧ HEq p' p ∧ HEq v' v := by
  subst M'
  subst K'
  exact ⟨p', v', h, HEq.rfl, HEq.rfl⟩

theorem shapes_cast_length {M K M' K' : ℕ} (hm : M = M') (hk : K = K') (cs : List (Change M K)) :
    ((cs.map (Change.cast hm hk)).filterMap Change.shape).length = (cs.filterMap Change.shape).length := by
  subst M'
  subst K'
  have eq : Change.cast (rfl : M = M) (rfl : K = K) = id := funext fun _ => rfl
  rw [eq, List.map_id]

end Change

private theorem corrected_heq {M K M' K' l count : ℕ} (hm : M = M') (hk : K = K')
    {p : Promotion l M K} {p' : Promotion l M' K'} {v : Option (PacketFormula count (l+1) M K)}
    {v' : Option (PacketFormula count (l+1) M' K')} (hp : HEq p' p) (hv : HEq v' v) :
    HEq (p'.width.corrected (d := count) v') (p.width.corrected (d := count) v) := by
  subst M'
  subst K'
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hv
  rfl

private theorem directSlot_heq {M K M' K' l : ℕ} (hm : M = M') (hk : K = K')
    {p : Promotion l M K} {p' : Promotion l M' K'} (hp : HEq p' p) :
    HEq p'.directSlot p.directSlot := by
  subst M'
  subst K'
  obtain rfl := eq_of_heq hp
  rfl

private theorem castAdd_last_heq {K K' l : ℕ} (hk : K = K') :
    HEq (Fin.castAdd K' (Fin.last l)) (Fin.castAdd K (Fin.last l)) := by
  subst K'
  rfl

private theorem isSome_heq {M K M' K' l count : ℕ} (hm : M = M') (hk : K = K')
    {v : Option (PacketFormula count (l+1) M K)} {v' : Option (PacketFormula count (l+1) M' K')}
    (hv : HEq v' v) : v'.isSome = v.isSome := by
  subst M'
  subst K'
  obtain rfl := eq_of_heq hv
  rfl

/-- A residual chain reads its start only through the flag, and its retention
only through the retained nodes and free inputs. -/
theorem ResidualChain.frame_transfer {X X' I I' U : Endpoint source} {l : ℕ}
    {p : Promotion l I.m I.k} {p' : Promotion l I'.m I'.k}
    {ret : Retention X I} {ret' : Retention X' I'} {w : StageWidth U} {ξ : Fin (U.n+U.k)}
    {atInsertion : Prop}
    (frame : (⟨I.m, I.k, I.F⟩ : Σ a b : ℕ, FlagSignature a b) = ⟨I'.m, I'.k, I'.F⟩)
    (hp : HEq p' p)
    (nodes : ∀ (a : Fin I.m) (a' : Fin I'.m), HEq a a' → a' ∈ range ret'.node → a ∈ range ret.node)
    (frees : ∀ (a : Fin I.k) (a' : Fin I'.k), HEq a a' → a' ∈ range ret'.free → a ∈ range ret.free)
    (chain : ResidualChain p ret U w ξ atInsertion) : ResidualChain p' ret' U w ξ atInsertion := by
  obtain ⟨same,length,node,sole,fresh,first,adj,direct,terminal,size,ratio⟩ := chain
  rcases I with ⟨T₀,m₀,k₀,n₀,d₀,F₀,b₀,Y₀,B₀,H₀⟩
  rcases I' with ⟨T₁,m₁,k₁,n₁,d₁,F₁,b₁,Y₁,B₁,H₁⟩
  cases frame
  obtain rfl := eq_of_heq hp
  refine ⟨same,length,node,sole,fun i => ⟨fun h => (fresh i).1 (nodes _ _ HEq.rfl h),(fresh i).2⟩,
    first,adj,direct,?_,size,ratio⟩
  intro j hj
  exact ⟨fun h => (terminal j hj).1 (frees _ _ HEq.rfl h),(terminal j hj).2⟩

namespace Segment

variable {X I Y J E : Endpoint source}

/-- A change passes its admission from its later tests, together with the
residual chain and logarithmic sensitivity at a first promotion. -/
theorem valid_of_tail_first (C : Segment X I E) (j : ℕ) (c : Change I.m I.k)
    (h : c.tailTest (C.stage j) (C.traces j))
    (first : ∀ (count l : ℕ) (b₀ : Space l) (p : Promotion l I.m I.k)
      (v : Option (PacketFormula count (l+1) I.m I.k)), c = .promotion count b₀ p v →
      ∀ (w : StageWidth (C.stage j)) (ξ z : Fin ((C.stage j).n + (C.stage j).k)),
        HEq w (p.width.corrected (d := count) v) → HEq ξ p.directSlot →
        HEq z (Fin.castAdd I.k (Fin.last l)) → C.structuralIndex j = 0 →
        ResidualChain p C.retention (C.stage j) w ξ True ∧
          LogSensitivity (C.stage j) w ξ z (if v.isSome then 1 / 2 else 1)) :
    C.validChange j c := by
  cases c with
  | promotion count b₀ p v =>
    obtain ⟨corr,w,ξ,z,hw,hξ,hz,reg,hit⟩ := h
    exact ⟨corr,w,ξ,z,hw,hξ,hz,reg,first count _ b₀ p v rfl w ξ z hw hξ hz,hit⟩
  | _ => exact h

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A start segment of selections and cuts, followed by an admitted calculation,
is admitted when the start retains no more nodes and free inputs than the
original start. Source: `05-elimination.tex:100–131,233–269,295–314`. -/
theorem extend_valid_front (V : Segment X I J) (S : Segment Y J E)
    (front : ∀ c ∈ V.changes, c.shape = none)
    (first : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (second : ∀ j c, S.changes[j]? = some c → S.validChange j c)
    (added : ∀ j ∉ range S.retention.position, ∃ l ∉ range V.retention.position,
      Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j))
    (nodes : ∀ (a : Fin J.m) (a' : Fin I.m), HEq a a' → a' ∈ range V.retention.node →
      a ∈ range S.retention.node)
    (frees : ∀ (a : Fin J.k) (a' : Fin I.k), HEq a a' → a' ∈ range V.retention.free →
      a ∈ range S.retention.free) :
    ∀ j c, (V.extend S.suffix).changes[j]? = some c →
      (V.extend S.suffix).validChange j c := by
  intro j c hc
  by_cases lt : j < V.changes.length
  · exact V.extend_valid_prefix S.suffix first j lt c hc
  obtain ⟨i, rfl⟩ : ∃ i, j = V.changes.length + i := ⟨j - V.changes.length, by omega⟩
  rw [V.extend_getElem?_tail S.suffix i] at hc
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
  have st : (V.extend S.suffix).stage (V.changes.length + i) = S.stage i :=
    V.extend_stage_tail S.suffix i
  have valid' := second i c' hc'
  have test := S.tailTest_of_valid i c' valid'
  have tail' : (c'.cast V.sameFlag.symm V.sameFree.symm).tailTest
      ((V.extend S.suffix).stage (V.changes.length + i))
      ((V.extend S.suffix).traces (V.changes.length + i)) := by
    rw [Change.tailTest_cast]
    apply Change.tailTest_transfer st.symm c' test
    intro ξ hξ
    obtain ⟨j, hj, path⟩ := hξ
    obtain ⟨l, hl, before⟩ := added j hj
    refine ⟨l, hl, ?_⟩
    rw [InputPlace.ofIndex_transfer, extend_changes, List.take_length_add_append, ← List.map_take]
    exact Change.preserves_append _ _ before ((Change.preserves_cast _ _ _ _ _).mpr path)
  apply valid_of_tail_first _ _ _ tail'
  intro count l b₀ p' v' eqc
  obtain ⟨q, v, rfl, hp, hv⟩ := Change.cast_eq_promotion V.sameFlag.symm V.sameFree.symm eqc
  have noShape : V.changes.filterMap Change.shape = [] := List.filterMap_eq_nil_iff.mpr front
  have frame : (⟨J.m, J.k, J.F⟩ : Σ a b : ℕ, FlagSignature a b) = ⟨I.m, I.k, I.F⟩ :=
    (Endpoint.Earlier.frame_eq V.earlier).symm
  obtain ⟨corr,w₀,ξ₀,z₀,hw₀,hξ₀,hz₀,reg,fst,hit⟩ := valid'
  rw [st]
  intro w ξ z hw hξ hz zero
  have zeroS : S.structuralIndex i = 0 := by
    have h := zero
    unfold structuralIndex at h ⊢
    rw [extend_changes, List.take_length_add_append, List.filterMap_append, List.length_append, noShape,
      List.length_nil, Nat.zero_add, ← List.map_take, Change.shapes_cast_length] at h
    exact h
  obtain ⟨chain, log⟩ := fst zeroS
  have ew : w = w₀ := eq_of_heq (hw.trans ((corrected_heq V.sameFlag.symm V.sameFree.symm hp hv).trans hw₀.symm))
  have eξ : ξ = ξ₀ := eq_of_heq (hξ.trans ((directSlot_heq V.sameFlag.symm V.sameFree.symm hp).trans hξ₀.symm))
  have ez : z = z₀ := eq_of_heq (hz.trans ((castAdd_last_heq V.sameFree.symm).trans hz₀.symm))
  subst ew eξ ez
  rw [isSome_heq V.sameFlag.symm V.sameFree.symm hv]
  exact ⟨ResidualChain.frame_transfer frame hp nodes frees chain, log⟩

#print axioms ResidualChain.frame_transfer
#print axioms valid_of_tail_first
#print axioms extend_valid_front

end Segment

end Hilbert16.CleanRoom
