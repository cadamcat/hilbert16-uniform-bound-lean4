import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ResidualOrigin
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.FlagSequences.LinearReduction
/-! # The recorded layout through the retested physical prefix

The new inputs of a retest remain independent through the
preceding ordinary replacements. Their actual retained positions
identify the final records on the original augmented start.
Source: `05-elimination.tex:84–98,334–381,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X U I₀ I E : Endpoint source}

namespace Segment

/-- The bijection of added positions through the physical prefix,
with the actual retained coordinate trace of each input. -/
structure AddedTrace (G : Segment X I₀ I) (ret : Retention U I) where
  origin : {j : Fin (I.n+I.k) // j ∉ range ret.position} ≃
    {j : Fin (I₀.n+I₀.k) // j ∉ range G.retention.position}
  path : ∀ j, Change.preserves G.changes (InputPlace.ofIndex (origin j).val) (InputPlace.ofIndex j.val)

set_option maxHeartbeats 2600000 in
/-- The actual passive traces of every added input give the
bijection of these positions. Distinct final coordinates have
distinct retained origins because they are independent coordinates
on the full space. -/
theorem addedTrace_of_passive (G : Segment X I₀ I) (ret : Retention U I)
    (dim : X.n = U.n) (free : X.k = U.k) (ordinary : I₀.n = I.n)
    (added : ∀ j ∉ range ret.position, ∃ l ∉ range G.retention.position,
      Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) :
    Nonempty (G.AddedTrace ret) := by
  have existsOrigin (j : {j : Fin (I.n+I.k) // j ∉ range ret.position}) :
      ∃ l : {j : Fin (I₀.n+I₀.k) // j ∉ range G.retention.position},
        Change.preserves G.changes (InputPlace.ofIndex l.val) (InputPlace.ofIndex j.val) := by
    obtain ⟨l,hl,path⟩ := added j.val j.property
    exact ⟨⟨l,hl⟩,path⟩
  choose origin path using existsOrigin
  have inj : Function.Injective origin := by
    intro j j' he
    apply Subtype.ext
    by_contra neq
    let x : Space (I.n+I.k) := Pi.single j.val 1
    have left := G.read_retained (path j) x
    have right := G.read_retained (path j') x
    rw [he] at left
    have eq := left.symm.trans right
    simp [x,Pi.single_apply,neq,Ne.symm neq] at eq
  have first := Fintype.card_congr G.retention.startOrder
  have second := Fintype.card_congr ret.startOrder
  simp only [Fintype.card_fin] at first second
  have card : ret.addedCount = G.retention.addedCount := by
    have free' := G.sameFree
    omega
  have bij : Function.Bijective origin := (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩
  exact ⟨⟨Equiv.ofBijective origin bij,path⟩⟩

#print axioms addedTrace_of_passive

end Segment

namespace Layout

variable {G : Segment X I₀ I} {V : Segment U I E}

section general

variable {extra : ℕ} (M : Layout V extra r)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Transport the final record layout back through the added
input traces of the preceding physical regular calculation. -/
def prependPhysicalLayout (trace : G.AddedTrace V.retention) (dim : X.n = U.n) (free : X.k = U.k)
    (oldFree : ∀ j : Fin X.k, (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j)) :
    Layout (G.extend V.suffix) extra r := by
  let record (j : Fin r) : {x : Fin (I.n+I.k) // x ∉ range V.retention.position} :=
    ⟨M.records j,(M.added _).mp (.inl ⟨j,rfl⟩)⟩
  let records : Fin r ↪ Fin (I₀.n+I₀.k) :=
    ⟨fun j => (trace.origin (record j)).val, fun j j' eq => M.records.injective
      (congrArg Subtype.val (trace.origin.injective (Subtype.ext eq)))⟩
  let exo (j : Fin extra) : {x : Fin (I.n+I.k) // x ∉ range V.retention.position} :=
    ⟨M.exogenous j,(M.added _).mp (.inr ⟨j,rfl⟩)⟩
  let exogenous : Fin extra ↪ Fin (I₀.n+I₀.k) :=
    ⟨fun j => (trace.origin (exo j)).val, fun j j' eq => M.exogenous.injective
      (congrArg Subtype.val (trace.origin.injective (Subtype.ext eq)))⟩
  have width : (X.n+extra)+X.k = (U.n+extra)+U.k := by omega
  have read (j : Fin r) (x : Space (E.n+E.k)) :
      (G.extend V.suffix).atStart x (records j) = V.atStart x (M.records j) := by
    rw [G.extend_atStart,Function.comp_apply]
    exact G.read_retained (trace.path (record j)) _
  refine { perm := (finCongr width).trans M.perm
           old := ?_
           records := records
           exogenous := exogenous
           added := ?_
           disjoint := ?_
           passive := ?_
           free_records := ?_
           bounded_records := ?_ }
  · intro j
    change M.perm (Fin.cast width (Fin.natAdd (X.n+extra) j)) = _
    have eq : Fin.cast width (Fin.natAdd (X.n+extra) j) = Fin.natAdd (U.n+extra) (Fin.cast free j) := Fin.ext (by simp [dim])
    rw [eq,M.old,oldFree]
  · intro j
    constructor
    · rintro (⟨u,rfl⟩ | ⟨u,rfl⟩)
      · exact (trace.origin (record u)).property
      · exact (trace.origin (exo u)).property
    · intro fresh
      obtain ⟨v,hv⟩ := trace.origin.surjective ⟨j,fresh⟩
      rcases (M.added v.val).mpr v.property with ⟨s,hs⟩ | ⟨s,hs⟩
      · left
        refine ⟨s,?_⟩
        have same : record s = v := Subtype.ext hs
        exact congrArg Subtype.val ((congrArg trace.origin same).trans hv)
      · right
        refine ⟨s,?_⟩
        have same : exo s = v := Subtype.ext hs
        exact congrArg Subtype.val ((congrArg trace.origin same).trans hv)
  · apply Set.disjoint_left.mpr
    rintro _ ⟨j,hj⟩ ⟨l,hl⟩
    have eq : trace.origin (record j) = trace.origin (exo l) := Subtype.ext (hj.trans hl.symm)
    have same := congrArg Subtype.val (trace.origin.injective eq)
    exact Set.disjoint_left.mp M.disjoint ⟨j,rfl⟩ ⟨l,same.symm⟩
  · intro j
    rw [Segment.extend_changes]
    have place : Fin.cast width (Fin.castAdd X.k (Fin.natAdd X.n j)) = Fin.castAdd U.k (Fin.natAdd U.n j) :=
      Fin.ext (by simp [dim])
    change Change.preserves (G.changes ++ V.suffix.changes.map (Change.cast G.sameFlag.symm G.sameFree.symm))
      (InputPlace.ofIndex (exogenous j))
      (InputPlace.ofIndex (M.perm (Fin.cast width (Fin.castAdd X.k (Fin.natAdd X.n j)))))
    rw [place]
    exact Change.preserves_append _ _ (trace.path (exo j))
      ((Change.preserves_cast _ _ _ _ _).mpr (M.passive j))
  · intro j q eq x hx
    rw [eq]
    exact (G.extend V.suffix).earlier.read_free (G.extend V.suffix).sameFree x q
  · intro j q eq
    have path := trace.path (record j)
    change Change.preserves G.changes (InputPlace.ofIndex (records j)) (InputPlace.ofIndex (M.records j)) at path
    rw [eq,InputPlace.ofIndex_left] at path
    have ord : ∃ t : Fin I.n, M.records j = Fin.castAdd I.k t := by
      generalize h : M.records j = u at path
      induction u using Fin.addCases with
      | left t => exact ⟨t,rfl⟩
      | right t =>
        rw [InputPlace.ofIndex_right] at path
        have impossible := (path.free_iff (i := t.val)).mpr rfl
        cases impossible
    obtain ⟨t,recordEq⟩ := ord
    obtain ⟨f,adm,positive,value⟩ := M.bounded_records j t recordEq
    exact ⟨f,adm,positive,fun x hx => (read j x).trans (value x hx)⟩

/-- The synchronized record positions are read through the added trace. -/
theorem prependPhysicalLayout_records (trace : G.AddedTrace V.retention) (dim : X.n = U.n)
    (free : X.k = U.k) (oldFree : ∀ j : Fin X.k, (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j))
    (j : Fin r) : (M.prependPhysicalLayout trace dim free oldFree).records j =
      (trace.origin ⟨M.records j,(M.added _).mp (.inl ⟨j,rfl⟩)⟩).val := rfl

/-- The remaining exogenous positions use that same trace. -/
theorem prependPhysicalLayout_exogenous (trace : G.AddedTrace V.retention) (dim : X.n = U.n)
    (free : X.k = U.k) (oldFree : ∀ j : Fin X.k, (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j))
    (j : Fin extra) : (M.prependPhysicalLayout trace dim free oldFree).exogenous j =
      (trace.origin ⟨M.exogenous j,(M.added _).mp (.inr ⟨j,rfl⟩)⟩).val := rfl

end general

variable (M : Layout V 0 r)

/-- The completed layout has consumed all the exogenous variables. -/
def prependPhysical (trace : G.AddedTrace V.retention) (dim : X.n = U.n) (free : X.k = U.k)
    (oldFree : ∀ j : Fin X.k, (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j)) :
    Layout (G.extend V.suffix) 0 r := M.prependPhysicalLayout trace dim free oldFree

/-- The global layout has the same independent coordinates and
record values at every admitted input as the local lifted layout. -/
theorem prependPhysical_record (trace : G.AddedTrace V.retention) (dim : X.n = U.n) (free : X.k = U.k)
    (oldFree : ∀ j : Fin X.k, (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j))
    (x : Space (E.n+E.k)) : (M.prependPhysical trace dim free oldFree).record x = M.record x := by
  funext j
  change (G.extend V.suffix).atStart x ((trace.origin ⟨M.records j,(M.added _).mp (.inl ⟨j,rfl⟩)⟩).val) = V.atStart x (M.records j)
  rw [G.extend_atStart,Function.comp_apply]
  exact G.read_retained (trace.path _) _

/-- The two final layouts substitute exactly the same independent
arguments, with only the finite ordinary index type reindexed. -/
theorem prependPhysical_assemble (trace : G.AddedTrace V.retention) (dim : X.n = U.n) (free : X.k = U.k)
    (oldFree : ∀ j : Fin X.k, (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j))
    (hits : (G.extend V.suffix).Hits) (localHits : V.Hits) (a : ℕ) (z : Space (X.n+0)) :
    (M.prependPhysical trace dim free oldFree).assemble a z =
      M.assemble a (spaceCongr (congrArg (·+0) dim) z) := by
  let width : (X.n+0)+X.k = (U.n+0)+U.k := by omega
  let dim' : X.n+0 = U.n+0 := congrArg (·+0) dim
  have same (j : Fin X.k) : X.field.freeInput (X.anchors.point ((G.extend V.suffix).index a)) j =
      U.field.freeInput (U.anchors.point (V.index a)) (Fin.cast free j) := by
    have g := hits.explicit _ (E.anchors.admissible a) j
    have v := localHits.explicit _ (E.anchors.admissible a) (Fin.cast free j)
    rw [hits.exact_hit,oldFree] at g
    rw [localHits.exact_hit] at v
    exact g.trans v.symm
  funext u
  change Fin.append z (X.field.freeInput (X.anchors.point ((G.extend V.suffix).index a)))
      (Fin.cast width.symm (M.perm.symm u)) =
    Fin.append (spaceCongr dim' z) (U.field.freeInput (U.anchors.point (V.index a))) (M.perm.symm u)
  generalize M.perm.symm u = j
  induction j using Fin.addCases with
  | left j =>
    have eq : Fin.cast width.symm (Fin.castAdd U.k j) = Fin.castAdd X.k (Fin.cast dim'.symm j) := Fin.ext rfl
    rw [eq,Fin.append_left,Fin.append_left,spaceCongr_apply]
  | right j =>
    have eq : Fin.cast width.symm (Fin.natAdd (U.n+0) j) = Fin.natAdd (X.n+0) (Fin.cast free.symm j) :=
      Fin.ext (by simp [dim])
    rw [eq,Fin.append_right,Fin.append_right]
    simpa only [Fin.cast_cast,Fin.cast_eq_self] using same (Fin.cast free.symm j)

/-- The ordinary anchors are the same in these two layouts. -/
theorem prependPhysical_anchor (trace : G.AddedTrace V.retention) (dim : X.n = U.n) (free : X.k = U.k)
    (oldFree : ∀ j : Fin X.k, (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j)) (a : ℕ) :
    spaceCongr (congrArg (·+0) dim) ((M.prependPhysical trace dim free oldFree).anchor a) = M.anchor a := by
  let width : (X.n+0)+X.k = (U.n+0)+U.k := by omega
  let dim' : X.n+0 = U.n+0 := congrArg (·+0) dim
  funext j
  rw [spaceCongr_apply]
  change E.anchors.point a (M.perm (Fin.cast width (Fin.castAdd X.k (Fin.cast dim'.symm j)))) =
    E.anchors.point a (M.perm (Fin.castAdd U.k j))
  congr 2

#print axioms prependPhysical_assemble
#print axioms prependPhysical_anchor

#print axioms prependPhysicalLayout
#print axioms prependPhysicalLayout_records
#print axioms prependPhysicalLayout_exogenous
#print axioms prependPhysical
#print axioms prependPhysical_record

end Layout
end Hilbert16.CleanRoom
