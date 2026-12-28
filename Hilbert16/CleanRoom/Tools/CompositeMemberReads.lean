import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionValid
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ComposedRecords
import Hilbert16.CleanRoom.Tools.ExtendBoundaryReads
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.ReplayedAddedInputs
import Hilbert16.CleanRoom.Tools.ReplayedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.Tools.TraceBlockLift
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.Retest.PrefixSupport
/-! # Bounded readings at the boundaries of a member of the composed family

A member of the composed family replays the composed start on its realization
and then follows a member of the smaller family. Its start adds three kinds of
ordinary input, in front: those which the realization adds, those which the
start of the smaller block adds, and those which the start of the replayed block
adds. The replay keeps the first two kinds, each at the place of an input which
the start of the smaller member adds, and the smaller member reads those
boundedly at each of its boundaries. The replayed block stores each input of the
third kind while it is unchanged; its replay on the start of the smaller block
stores the shifted input at the partner of the store, and the replay on the
realization stores it once more shifted at the same change. So every added
ordinary input of the member is a bounded reading at each of its boundaries.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,108–118,233–269,334–352,413–418,649–673,935–937`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem absorb_ordinary_retype' {d n m k d' n' m' k' : ℕ} (z : Fin n)
    (hd : d = d') (hn : n = n') (hm : m = m') (hk : k = k') :
    Instruction.absorb (PacketFormula.ordinary z : PacketFormula d n m k) =
      Instruction.absorb (PacketFormula.ordinary (Fin.cast hn z) : PacketFormula d' n' m' k') := by
  subst hd hn hm hk
  rfl

/-- The raised replay of the store of an ordinary input stores that input
shifted past the added block. -/
theorem RaisedInstruction.absorb_ordinary {e M K δ d l M' K' : ℕ} {z : Fin l} {j : Instruction}
    (h : RaisedInstruction source e M K δ (.absorb (PacketFormula.ordinary z : PacketFormula d l M' K')) j) :
    ∃ z' : Fin (e+l), z'.val = e + z.val ∧
      j = .absorb (PacketFormula.ordinary z' : PacketFormula (d+δ) (e+l) M K) := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,names⟩ := h
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨f₀,old,new⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hd,hn,hm',hk',same⟩ := Instruction.absorb.inj old
  subst hd hn hm' hk'
  obtain rfl := eq_of_heq same
  have ord : V.n = e + U.n := by omega
  have count : V.d + 1 = U.d + 1 + δ := by omega
  refine ⟨Fin.cast ord (p.ordinary z),?_,?_⟩
  · show (p.ordinary z).val = e + z.val
    rw [pass.1,size]
  · rw [new]
    exact absorb_ordinary_retype' (p.ordinary z) count ord hm hk

/-- A raised replay of a store of an ordinary input is the store of the shifted input. -/
theorem RaisedRetestedChange.store_ordinary {e δ M K M' K' d l : ℕ} {z : Fin l} {c : Change M K}
    (h : RaisedRetestedChange source e δ
      (Change.store (PacketFormula.ordinary z : PacketFormula d l M' K')) c) :
    ∃ z' : Fin (e+l), z'.val = e + z.val ∧
      c = Change.store (PacketFormula.ordinary z' : PacketFormula (d+δ) (e+l) M K) := by
  have pairs : List.Forall₂ (RaisedInstruction source e M K δ)
      [Instruction.absorb (PacketFormula.ordinary z : PacketFormula d l M' K')] c.instructions := h.1
  obtain ⟨j,rest,hj,hrest,eq⟩ := List.forall₂_cons_left_iff.mp pairs
  rw [List.forall₂_nil_left_iff] at hrest
  subst hrest
  obtain ⟨z',val,rfl⟩ := hj.absorb_ordinary
  refine ⟨z',val,?_⟩
  cases c
  case store d₁ n₁ f =>
    simp only [Change.instructions,List.cons.injEq,and_true] at eq
    obtain ⟨hd,hn,_,_,same⟩ := Instruction.absorb.inj eq
    subst hd hn
    rw [eq_of_heq same]
  all_goals simp [Change.instructions,Replacement.regular,Replacement.system,Replacement.thickness,
    Replacement.withFresh,Replacement.promotion] at eq

/-- The raised replayed changes keep each input of the added passive block. -/
theorem RaisedRetestedChange.preserves_added_ordinary {e δ M K M' K' : ℕ}
    {cs : List (Change M K)} {ds : List (Change M' K')}
    (pairs : List.Forall₂ (RaisedRetestedChange source e δ) cs ds) {x : ℕ} (hx : x < e) :
    Change.preserves ds (.ordinary x) (.ordinary x) := by
  induction pairs with
  | nil => rfl
  | @cons c d cs ds head tail ih =>
    have right : (d :: ds).filterMap Change.shape = d.shape.toList ++ ds.filterMap Change.shape := by
      cases h : d.shape <;> simp [h]
    rw [Change.preserves,right,follows_append]
    refine ⟨.ordinary x,?_,ih⟩
    cases h : d.shape with
    | none => rfl
    | some sh => exact ⟨.ordinary x,head.2.2.2.2.2 x hx sh h,rfl⟩

/-- An input stored by a list while it is unchanged is stored by its raised
replay at the same change, shifted past the added block. -/
theorem raised_replayed_store {e δ M K M' K' : ℕ} {cs : List (Change M' K')} {ds : List (Change M K)}
    {f : Fin K' ↪o Fin K} (pairs : List.Forall₂ (RaisedReplay source e δ f) cs ds)
    {t d l : ℕ} {z : Fin l} {i : ℕ}
    (stored : cs[t]? = some (Change.store (PacketFormula.ordinary z : PacketFormula d l M' K')))
    (kept : Change.preserves (cs.take t) (.ordinary i) (.ordinary z)) :
    ∃ z' : Fin (e+l), t < ds.length ∧
      ds[t]? = some (Change.store (PacketFormula.ordinary z' : PacketFormula (d+δ) (e+l) M K)) ∧
      Change.preserves (ds.take t) (.ordinary (e+i)) (.ordinary z') := by
  have ht := (List.getElem?_eq_some_iff.mp stored).1
  have ht' : t < ds.length := pairs.length_eq ▸ ht
  have pair := (List.forall₂_iff_get.mp pairs).2 t ht ht'
  have left : cs.get ⟨t,ht⟩ = Change.store (PacketFormula.ordinary z : PacketFormula d l M' K') :=
    (List.getElem?_eq_some_iff.mp stored).2
  rw [left] at pair
  obtain ⟨z',val,eq⟩ := pair.1.store_ordinary
  refine ⟨z',ht',?_,?_⟩
  · rw [List.getElem?_eq_getElem ht']
    exact congrArg some eq
  · have shifted := Change.preserves_shifted_ordinary (e := e)
      ((List.forall₂_take t pairs).imp fun _ _ h => fun i j old => h.1.keeps_shifted h.2.1 i j old) kept
    rw [val]
    exact shifted

/-- An input stored by a prefix while it is unchanged is stored by the replay
of the prefix in front of a response at the partner of the store, shifted past
the inputs which the start of the response adds. -/
theorem Retention.ReplayedAlong.partner_store {X I E J K : Endpoint source} {p : Retention E K}
    {s σ : ℕ → ℕ} {q : Retention I J} {B : Segment X I E} {C : Segment X J K}
    (rep : p.ReplayedAlong s q B C σ) {t d l : ℕ} {z : Fin l} {i : ℕ}
    (stored : B.changes[t]? = some (Change.store (PacketFormula.ordinary z : PacketFormula d l I.m I.k)))
    (kept : Change.preserves (B.changes.take t) (.ordinary i) (.ordinary z)) :
    ∃ z' : Fin (K.n - E.n + l), σ t < C.changes.length ∧
      C.changes[σ t]? =
        some (Change.store (PacketFormula.ordinary z' : PacketFormula d (K.n - E.n + l) J.m J.k)) ∧
      Change.preserves (C.changes.take (σ t)) (.ordinary (K.n - E.n + i)) (.ordinary z') := by
  have ht := (List.getElem?_eq_some_iff.mp stored).1
  obtain ⟨hσ, pair, _⟩ := rep.2.2.1 t ht
  have left : B.changes[t] = Change.store (PacketFormula.ordinary z : PacketFormula d l I.m I.k) :=
    (List.getElem?_eq_some_iff.mp stored).2
  rw [left] at pair
  obtain ⟨z',val,eq⟩ := pair.1.store_ordinary
  obtain ⟨ws, pre, iff⟩ := rep.partners ht.le
  have shifted := Change.preserves_shifted_ordinary (e := K.n - E.n)
    (pre.imp fun _ _ h => fun i j old => h.1.keeps_shifted h.2.1 i j old) kept
  rw [← val] at shifted
  refine ⟨z', hσ, ?_, (iff _ _).mpr shifted⟩
  rw [List.getElem?_eq_getElem hσ]
  exact congrArg some eq

/-- Every added ordinary input of a member of the composed family is a bounded
reading at each of its boundaries, when the replay on the realization keeps the
inputs which the realization adds, keeps each kept input of the replayed
composed start shifted past them, and stores each stored one shifted. -/
theorem Segment.composite_member_boundaryReads_of {X X' J I' D V' J₁ K E : Endpoint source}
    (W : Segment X X' D) (storesW : W.StoresRecords)
    (B : Segment D I' V') (passB : B.retention.Passive)
    {q₂ : Retention X' J} (R₂ : Segment X J I') {s σ : ℕ → ℕ}
    (rep : B.retention.ReplayedAlong s q₂ W R₂ σ) (ins : B.retention.sameInsertion q₂)
    (ret₂ : R₂.retention = W.retention.compose q₂)
    {p : Retention J J₁} {out : Retention I' K} (passOut : out.Passive) (same : out.sameInsertion p)
    (G : Segment X J₁ K) (retG : G.retention = R₂.retention.compose p)
    (frontG : ∀ x < J₁.n - J.n, Change.preserves G.changes (.ordinary x) (.ordinary x))
    (keepG : ∀ x, Change.preserves R₂.changes (.ordinary x) (.ordinary x) →
      Change.preserves G.changes (.ordinary (J₁.n - J.n + x)) (.ordinary (J₁.n - J.n + x)))
    (storeG : ∀ (t d l : ℕ) (z : Fin l) (x : ℕ),
      R₂.changes[t]? = some (.store (.ordinary z : PacketFormula d l J.m J.k)) →
      Change.preserves (R₂.changes.take t) (.ordinary x) (.ordinary z) →
      ∃ (t' d' l' : ℕ) (z' : Fin l'), t' < G.changes.length ∧
        G.changes[t']? = some (.store (.ordinary z' : PacketFormula d' l' J₁.m J₁.k)) ∧
        Change.preserves (G.changes.take t') (.ordinary (J₁.n - J.n + x)) (.ordinary z'))
    (S : Segment D K E) (ordS : ∀ z, S.retention.ordinary z = out.ordinary (B.retention.ordinary z))
    (readsS : S.BoundaryReads) :
    (G.extend S.suffix).BoundaryReads := by
  intro j hj i fresh
  change Fin.castAdd J₁.k i ∉ range G.retention.position at fresh
  have pass : p.Passive := same.2.2.1
  have count : J₁.n - J.n = K.n - I'.n := same.2.2.2
  have qpass : q₂.Passive := ins.2.2.1
  have size : J.n - X'.n = I'.n - D.n := ins.2.2.2
  have leJ₁ : J.n ≤ J₁.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have leJ : X'.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q₂.ordinary
  have leK : I'.n ≤ K.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding out.ordinary
  have leI : D.n ≤ I'.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding B.retention.ordinary
  -- the inputs in front of the start of the smaller member are added by it
  have outsideS : ∀ z : Fin K.n, z.val < (K.n - I'.n) + (I'.n - D.n) →
      Fin.castAdd K.k z ∉ range S.retention.position := by
    intro z hz
    rintro ⟨y, hy⟩
    induction y using Fin.addCases with
    | left w =>
      simp only [Retention.position, Fin.addCases_left] at hy
      have val := congrArg Fin.val hy
      simp only [Fin.val_castAdd] at val
      rw [ordS, passOut.1, passB.1] at val
      omega
    | right g =>
      simp only [Retention.position, Fin.addCases_right] at hy
      have val := congrArg Fin.val hy
      simp only [Fin.val_natAdd, Fin.val_castAdd] at val
      omega
  have readS : ∀ z : Fin K.n, z.val < (K.n - I'.n) + (I'.n - D.n) →
      ∀ j ≤ S.suffix.changes.length, (S.suffix.atBoundary j).boundedOutput (Fin.castAdd K.k z) :=
    fun z hz j hj => (Segment.suffix_atBoundary_boundedOutput S j _).mpr (readsS j hj z (outsideS z hz))
  revert j
  by_cases front : i.val < J₁.n - J.n
  · -- an input which the realization adds
    obtain ⟨z, hz⟩ : ∃ z : Fin K.n, z.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
    have keep : Change.preserves G.changes (.ordinary i.val) (.ordinary z.val) := by
      rw [hz]
      exact frontG i.val front
    exact G.extend_boundary_read_of_kept S.suffix i z keep (readS z (by omega))
  obtain ⟨y, hiy⟩ : ∃ y : Fin J.n, i.val = (J₁.n - J.n) + y.val :=
    ⟨⟨i.val - (J₁.n - J.n), by omega⟩, by simp only; omega⟩
  have freshR : Fin.castAdd J.k y ∉ range R₂.retention.position := by
    rintro ⟨a, ha⟩
    apply fresh
    refine ⟨a, ?_⟩
    rw [retG, Retention.compose_position, Function.comp_apply, ha]
    simp only [Retention.position, Fin.addCases_left]
    congr 1
    apply Fin.ext
    rw [pass.1]
    exact hiy.symm
  by_cases inserted : y.val < I'.n - D.n
  · -- an input which the start of the smaller block adds
    obtain ⟨z, hz⟩ : ∃ z : Fin K.n, z.val = (J₁.n - J.n) + y.val := ⟨⟨(J₁.n - J.n) + y.val, by omega⟩, rfl⟩
    have whole := rep.2.2.2.1 W.changes.length le_rfl
    rw [List.take_length, rep.2.1, List.take_length] at whole
    obtain ⟨zs, pairs', transfer⟩ := whole.partners_preserve
    have keepR : Change.preserves R₂.changes (.ordinary y.val) (.ordinary y.val) :=
      (transfer _ _).mpr (LiftedRetestedChange.preserves_added_ordinary (pairs'.imp fun _ _ h => h.1) inserted)
    have keep : Change.preserves G.changes (.ordinary i.val) (.ordinary z.val) := by
      rw [hiy, hz]
      exact keepG y.val keepR
    exact G.extend_boundary_read_of_kept S.suffix i z keep (readS z (by omega))
  · -- an input which the start of the replayed block adds, stored by it
    obtain ⟨w, hyw⟩ : ∃ w : Fin X'.n, y.val = (I'.n - D.n) + w.val :=
      ⟨⟨y.val - (I'.n - D.n), by omega⟩, by simp only; omega⟩
    have freshW : Fin.castAdd X'.k w ∉ range W.retention.position := by
      rintro ⟨a, ha⟩
      apply freshR
      refine ⟨a, ?_⟩
      rw [ret₂, Retention.compose_position, Function.comp_apply, ha]
      simp only [Retention.position, Fin.addCases_left]
      congr 1
      apply Fin.ext
      rw [qpass.1, size]
      exact hyw.symm
    obtain ⟨t, d, l, z, stored, kept⟩ := storesW w freshW
    obtain ⟨z', _, stored', kept'⟩ := rep.partner_store stored kept
    obtain ⟨t', d', l', z'', hlt, stored'', kept''⟩ := storeG _ _ _ _ _ stored' kept'
    have keep : Change.preserves (G.changes.take t') (.ordinary i.val) (.ordinary z''.val) := by
      rw [hiy, hyw]
      exact kept''
    exact G.extend_boundary_read_of_stored S.suffix hlt i stored'' keep

/-- Every added ordinary input of a member of the composed family whose replay on
the realization is raised change by change is a bounded reading at each of its
boundaries. -/
theorem Segment.composite_member_boundaryReads {X X' J I' D V' J₁ K E : Endpoint source}
    (W : Segment X X' D) (storesW : W.StoresRecords)
    (B : Segment D I' V') (passB : B.retention.Passive)
    {q₂ : Retention X' J} (R₂ : Segment X J I') {s σ : ℕ → ℕ}
    (rep : B.retention.ReplayedAlong s q₂ W R₂ σ) (ins : B.retention.sameInsertion q₂)
    (ret₂ : R₂.retention = W.retention.compose q₂)
    {p : Retention J J₁} {out : Retention I' K} (passOut : out.Passive) (same : out.sameInsertion p)
    (G : Segment X J₁ K) (retG : G.retention = R₂.retention.compose p) {δ : ℕ}
    (pairs : List.Forall₂ (RaisedReplay source (J₁.n - J.n) δ p.free) R₂.changes G.changes)
    (S : Segment D K E) (ordS : ∀ z, S.retention.ordinary z = out.ordinary (B.retention.ordinary z))
    (readsS : S.BoundaryReads) :
    (G.extend S.suffix).BoundaryReads := by
  have rows : List.Forall₂ (fun c d => ∀ i j,
      Follows Shape.keeps c.shape.toList (.ordinary i) (.ordinary j) →
        Follows Shape.keeps d.shape.toList (.ordinary (J₁.n - J.n + i)) (.ordinary (J₁.n - J.n + j)))
      R₂.changes G.changes :=
    pairs.imp fun _ _ h => fun i j old => h.1.keeps_shifted h.2.1 i j old
  refine Segment.composite_member_boundaryReads_of W storesW B passB R₂ rep ins ret₂ passOut same G retG
    (fun x hx => RaisedRetestedChange.preserves_added_ordinary (pairs.imp fun _ _ h => h.1) hx)
    (fun x keepR => Change.preserves_shifted_ordinary rows keepR) ?_ S ordS readsS
  intro t d l z x stored kept
  obtain ⟨z', hlt, stored', kept'⟩ := raised_replayed_store pairs stored kept
  exact ⟨t, d + δ, J₁.n - J.n + l, z', hlt, stored', kept'⟩

#print axioms RaisedInstruction.absorb_ordinary
#print axioms RaisedRetestedChange.store_ordinary
#print axioms RaisedRetestedChange.preserves_added_ordinary
#print axioms raised_replayed_store
#print axioms Retention.ReplayedAlong.partner_store
#print axioms Segment.composite_member_boundaryReads_of
#print axioms Segment.composite_member_boundaryReads

end Hilbert16.CleanRoom
