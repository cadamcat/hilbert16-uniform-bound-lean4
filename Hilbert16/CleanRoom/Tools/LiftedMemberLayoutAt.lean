import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.LiftedMemberLayout
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.ReplayedAddedInputs
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
/-! # The layout of a member replayed on a realization with one added input of either kind

The realization of the start of a block adds one input, ordinary or free, and
the replay of the block keeps it: an added ordinary input stands in the passive
block in front, and no replayed promotion consumes an added free input. The
input of the start of the replay which the realization misses is kept to the
input of the end which the comparison of the two ends misses. The inputs of the
end of the replay are the inputs of the end of the block, placed by the
comparison, and this one missed input, which is the exogenous input of the
member.
Source: `05-elimination.tex:84–98,100–118,233–245,334–352,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem range_heq_cast' {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq f g) (y : Fin c) :
    y ∈ range f ↔ Fin.cast hc y ∈ range g := by
  subst ha hc
  rw [eq_of_heq h]
  simp

/-- Each input of the end of a replay which the comparison of the two ends
misses is kept from an input of the start of the replay which the realization
misses. -/
theorem replayed_added_input_at {X I E J K : Endpoint source}
    (B : Segment X I E) (C : Segment X J K) (p : Retention E K) (q : Retention I J)
    (pass : p.Passive) (insertion : p.sameInsertion q)
    (pairs : List.Forall₂ (LiftedReplay source (K.n-E.n) q.free) B.changes C.changes) :
    ∀ j ∉ range p.position, ∃ l ∉ range q.position,
      Change.preserves C.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j) := by
  have kI : I.k = E.k := B.sameFree
  have kJ : J.k = K.k := C.sameFree
  have qpass := insertion.2.2.1
  have size := insertion.2.2.2
  have leJ : I.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have leK : E.n ≤ K.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  intro j fresh
  induction j using Fin.addCases with
  | left o =>
    have small : o.val < K.n - E.n := by
      by_contra! big
      apply fresh
      refine ⟨Fin.castAdd E.k ⟨o.val - (K.n - E.n),by omega⟩,?_⟩
      simp only [Retention.position,Fin.addCases_left]
      congr 1
      apply Fin.ext
      rw [pass.1]
      simp only
      omega
    let l : Fin (J.n+J.k) := Fin.castAdd J.k ⟨o.val,by omega⟩
    refine ⟨l,?_,?_⟩
    · rintro ⟨y,hy⟩
      induction y using Fin.addCases with
      | left i =>
        simp only [l,Retention.position,Fin.addCases_left] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_castAdd] at val
        rw [qpass.1] at val
        omega
      | right g =>
        simp only [l,Retention.position,Fin.addCases_right] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_natAdd,Fin.val_castAdd] at val
        omega
    · simp only [l,InputPlace.ofIndex_left]
      exact LiftedRetestedChange.preserves_added_ordinary (pairs.imp fun _ _ h => h.1) small
  | right f =>
    have notFree : f ∉ range p.free := by
      rintro ⟨g,rfl⟩
      exact fresh ⟨Fin.natAdd E.n g,by simp [Retention.position]⟩
    let f' : Fin J.k := Fin.cast kJ.symm f
    have notQ : f' ∉ range q.free := by
      rw [range_heq_cast' kI kJ insertion.2.1 f']
      simpa [f'] using notFree
    refine ⟨Fin.natAdd J.n f',?_,?_⟩
    · rintro ⟨y,hy⟩
      induction y using Fin.addCases with
      | left i =>
        simp only [Retention.position,Fin.addCases_left] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_natAdd,Fin.val_castAdd] at val
        omega
      | right g =>
        simp only [Retention.position,Fin.addCases_right] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_natAdd] at val
        exact notQ ⟨g,Fin.ext (by omega)⟩
    · have kept := LiftedResidual.preserves_added_free (pairs.imp fun _ _ h => h.2.1) f' notQ
      simpa [InputPlace.ofIndex,f'] using kept

/-- A comparison which adds one input misses exactly one input. -/
theorem Retention.missing_unique {E D : Endpoint source} (q : Retention E D) (size : D.n + D.k = E.n + E.k + 1) :
    ∃ c, c ∉ range q.position ∧ ∀ d, d ∉ range q.position → d = c :=
  exists_missing_of_size q.positionEmbedding size (Fintype.card_fin _)

/-- When the realization and the comparison of the two ends each add one input,
the replay keeps the missed input of its start to the missed input of its end. -/
theorem replayed_missing_kept {X I E J K : Endpoint source}
    (B : Segment X I E) (C : Segment X J K) (p : Retention E K) (q : Retention I J)
    (pass : p.Passive) (insertion : p.sameInsertion q)
    (pairs : List.Forall₂ (LiftedReplay source (K.n-E.n) q.free) B.changes C.changes)
    (size : J.n + J.k = I.n + I.k + 1) {cJ : Fin (J.n + J.k)} (hcJ : cJ ∉ range q.position)
    {cK : Fin (K.n + K.k)} (hcK : cK ∉ range p.position) :
    Change.preserves C.changes (InputPlace.ofIndex cJ) (InputPlace.ofIndex cK) := by
  obtain ⟨l, hl, kept⟩ := replayed_added_input_at B C p q pass insertion pairs cK hcK
  obtain ⟨c, _, uniq⟩ := q.missing_unique size
  have e : l = cJ := (uniq l hl).trans (uniq cJ hcJ).symm
  rw [← e]
  exact kept

set_option maxHeartbeats 4000000 in
/-- The layout of a member which replays a block on a realization of its start
with one added input: the input which the realization misses is the one
exogenous input, and the records are the records of the block, placed by the
realization. The readings of the free and the bounded records and the old free
inputs are given. -/
def Layout.liftedOnAt {Z I V J K : Endpoint source} {B : Segment Z I V} {r : ℕ} (L : Layout B 0 r)
    {C : Segment Z J K} {p : Retention I J} (out : Retention V K)
    (size : J.n + J.k = I.n + I.k + 1) (sizeK : K.n + K.k = V.n + V.k + 1)
    {cJ : Fin (J.n + J.k)} (hcJ : cJ ∉ range p.position)
    {cK : Fin (K.n + K.k)} (hcK : cK ∉ range out.position)
    (keep : Change.preserves C.changes (InputPlace.ofIndex cJ) (InputPlace.ofIndex cK))
    (ret : C.retention = B.retention.compose p)
    (oldFree : ∀ j, Fin.natAdd K.n (out.free (B.oldFree j)) = Fin.natAdd K.n (C.oldFree j))
    (freeRec : ∀ i j, p.position (L.records i) = Fin.natAdd J.n j →
      ∀ x ∈ K.field.core.realDomain, C.atStart x (p.position (L.records i)) =
        K.field.freeInput x (Fin.cast C.sameFree j))
    (boundedRec : ∀ i j, p.position (L.records i) = Fin.castAdd J.k j →
      C.boundedOutput (p.position (L.records i))) :
    Layout C 1 r where
  perm := liftedPerm L.perm out.positionEmbedding sizeK cK hcK
  old j := by
    refine (liftedPerm_free L.perm out.positionEmbedding _ _ _ j).trans ?_
    rw [L.old j]
    simp only [Retention.positionEmbedding, Function.Embedding.coeFn_mk, Retention.position,
      Fin.addCases_right]
    exact oldFree j
  records := L.records.trans p.positionEmbedding
  exogenous := ⟨fun _ => cJ, fun a b _ => Subsingleton.elim a b⟩
  added l := by
    rw [ret, Retention.compose_position]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨_, rfl⟩)
      · rintro ⟨y, hy⟩
        have eq := p.position_injective hy
        exact (L.added (L.records i)).mp (Or.inl ⟨i, rfl⟩) ⟨y, eq⟩
      · rintro ⟨y, hy⟩
        exact hcJ ⟨_, hy⟩
    · intro outside
      by_cases inP : l ∈ range p.position
      · obtain ⟨m, rfl⟩ := inP
        have mOut : m ∉ range B.retention.position := by
          rintro ⟨y, rfl⟩
          exact outside ⟨y, rfl⟩
        rcases (L.added m).mpr mOut with ⟨i, rfl⟩ | ⟨i, _⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact i.elim0
      · obtain ⟨c, _, uniq⟩ := p.missing_unique size
        have here := (uniq l inP).trans (uniq cJ hcJ).symm
        exact Or.inr ⟨0, here.symm⟩
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨_, hy⟩
    exact hcJ ⟨L.records i, hy.symm⟩
  passive i := by
    have i0 : i = 0 := Subsingleton.elim _ _
    subst i0
    show Change.preserves C.changes (InputPlace.ofIndex cJ)
      (InputPlace.ofIndex (liftedPerm L.perm out.positionEmbedding sizeK cK hcK
        (Fin.castAdd Z.k (Fin.natAdd Z.n (0 : Fin 1)))))
    rw [liftedPerm_exogenous L.perm out.positionEmbedding sizeK cK hcK]
    exact keep
  free_records i j h := freeRec i j h
  bounded_records i j h := boundedRec i j h

/-- The layout of the replayed member from the comparison of the two ends, with
the missed input of the realization as its exogenous input. -/
def Layout.liftedMemberAt {Z I V J K : Endpoint source} {B : Segment Z I V} {r : ℕ} (L : Layout B 0 r)
    {C : Segment Z J K} {p : Retention I J} (out : Retention V K)
    (size : J.n + J.k = I.n + I.k + 1) (sizeK : K.n + K.k = V.n + V.k + 1)
    {cJ : Fin (J.n + J.k)} (hcJ : cJ ∉ range p.position)
    {cK : Fin (K.n + K.k)} (hcK : cK ∉ range out.position)
    (outPass : out.Passive) (ins : out.sameInsertion p)
    (ret : C.retention = B.retention.compose p)
    (pairs : List.Forall₂ (LiftedReplay source (K.n - V.n) p.free) B.changes C.changes)
    (boundedRec : ∀ i j, p.position (L.records i) = Fin.castAdd J.k j →
      C.boundedOutput (p.position (L.records i))) :
    Layout C 1 r :=
  L.liftedOnAt out size sizeK hcJ hcK (replayed_missing_kept B C out p outPass ins pairs size hcJ hcK)
    ret (Layout.lifted_oldFree ret ins) (fun i j h x _ => by rw [h]; exact C.atStart_free x j) boundedRec

theorem Layout.liftedMemberAt_exogenous {Z I V J K : Endpoint source} {B : Segment Z I V} {r : ℕ}
    (L : Layout B 0 r) {C : Segment Z J K} {p : Retention I J} (out : Retention V K)
    (size : J.n + J.k = I.n + I.k + 1) (sizeK : K.n + K.k = V.n + V.k + 1)
    {cJ : Fin (J.n + J.k)} (hcJ : cJ ∉ range p.position)
    {cK : Fin (K.n + K.k)} (hcK : cK ∉ range out.position)
    (outPass : out.Passive) (ins : out.sameInsertion p)
    (ret : C.retention = B.retention.compose p)
    (pairs : List.Forall₂ (LiftedReplay source (K.n - V.n) p.free) B.changes C.changes)
    (boundedRec : ∀ i j, p.position (L.records i) = Fin.castAdd J.k j →
      C.boundedOutput (p.position (L.records i))) (i : Fin 1) :
    (L.liftedMemberAt out size sizeK hcJ hcK outPass ins ret pairs boundedRec).exogenous i = cJ := rfl

theorem Layout.liftedMemberAt_records {Z I V J K : Endpoint source} {B : Segment Z I V} {r : ℕ}
    (L : Layout B 0 r) {C : Segment Z J K} {p : Retention I J} (out : Retention V K)
    (size : J.n + J.k = I.n + I.k + 1) (sizeK : K.n + K.k = V.n + V.k + 1)
    {cJ : Fin (J.n + J.k)} (hcJ : cJ ∉ range p.position)
    {cK : Fin (K.n + K.k)} (hcK : cK ∉ range out.position)
    (outPass : out.Passive) (ins : out.sameInsertion p)
    (ret : C.retention = B.retention.compose p)
    (pairs : List.Forall₂ (LiftedReplay source (K.n - V.n) p.free) B.changes C.changes)
    (boundedRec : ∀ i j, p.position (L.records i) = Fin.castAdd J.k j →
      C.boundedOutput (p.position (L.records i))) (i : Fin r) :
    (L.liftedMemberAt out size sizeK hcJ hcK outPass ins ret pairs boundedRec).records i =
      p.position (L.records i) := rfl

#print axioms replayed_added_input_at
#print axioms Retention.missing_unique
#print axioms replayed_missing_kept
#print axioms Layout.liftedOnAt
#print axioms Layout.liftedMemberAt
#print axioms Layout.liftedMemberAt_exogenous

end Hilbert16.CleanRoom
