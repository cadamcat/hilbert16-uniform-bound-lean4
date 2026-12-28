import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.ReplayedAddedInputs
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.CleanRoom.Tools.TraceReplayedSegment
/-! # The layout of a member replayed on a realization with one added input

The realization of the start of a block adds one ordinary input, and the replay
of the block carries it to the end unchanged. The inputs of the end of the
replay are the inputs of the end of the block, placed by the comparison of the
two ends, and the one added input, which the comparison misses. This file builds
the bijection of the inputs: the independent inputs of the original chart, with
the added input as the one exogenous input between its ordinary and its free
block, onto the inputs of the end of the replay.
Source: `05-elimination.tex:84–98,233–245,334–352,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- An embedding which misses one point is a bijection once that point is added. -/
def extendMissing {α : Type} [Fintype α] {n : ℕ} (f : α ↪ Fin (n+1)) (c : Fin (n+1))
    (hc : c ∉ Set.range f) (card : Fintype.card α = n) : Option α ≃ Fin (n+1) :=
  Equiv.ofBijective (fun o => o.elim c f) <| by
    have inj : Function.Injective (fun o : Option α => o.elim c f) := by
      intro a b h
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b => exact (hc ⟨b, h.symm⟩).elim
      | some a =>
        cases b with
        | none => exact (hc ⟨a, h⟩).elim
        | some b => exact congrArg some (f.injective h)
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩
    simp [card]

@[simp] theorem extendMissing_none {α : Type} [Fintype α] {n : ℕ} (f : α ↪ Fin (n+1)) (c : Fin (n+1))
    (hc : c ∉ Set.range f) (card : Fintype.card α = n) : extendMissing f c hc card none = c := rfl

@[simp] theorem extendMissing_some {α : Type} [Fintype α] {n : ℕ} (f : α ↪ Fin (n+1)) (c : Fin (n+1))
    (hc : c ∉ Set.range f) (card : Fintype.card α = n) (a : α) :
    extendMissing f c hc card (some a) = f a := rfl

/-- An embedding of `n` points into `n+1` points misses exactly one point. -/
theorem exists_missing {α : Type} [Fintype α] {n : ℕ} (f : α ↪ Fin (n+1)) (card : Fintype.card α = n) :
    ∃ c, c ∉ Set.range f ∧ ∀ d, d ∉ Set.range f → d = c := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c ∉ Set.range f := by
    by_contra all
    have surj : Function.Surjective f := fun y => by
      by_contra h
      exact all ⟨y, h⟩
    have le := Fintype.card_le_of_surjective f surj
    rw [Fintype.card_fin, card] at le
    omega
  refine ⟨c, hc, fun d hd => ?_⟩
  by_contra ne
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact ne (Fin.ext (by have := d.isLt; have := c.isLt; omega))
  -- the image of f misses both c and d, so it has at most n - 1 points
  have sub : (Finset.univ.map f) ⊆ ({c, d} : Finset (Fin (n+1)))ᶜ := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hy
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hc ⟨a, h⟩, fun h => hd ⟨a, h⟩⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_map, Finset.card_univ, card, Finset.card_compl, Finset.card_pair (Ne.symm ne),
    Fintype.card_fin] at le
  omega

/-- The bijection of the inputs of a lifted layout: the independent inputs of
the original chart through the old bijection and the comparison of the ends, and
the added exogenous input, between the ordinary and the free block, onto the one
input which the comparison misses. -/
def liftedPerm {a k N M : ℕ} (perm : Fin ((a+0)+k) ≃ Fin N) (pos : Fin N ↪ Fin M) (size : M = N + 1)
    (c : Fin M) (hc : c ∉ Set.range pos) : Fin ((a+1)+k) ≃ Fin M :=
  (finCongr (by omega : (a+1)+k = ((a+0)+k)+1)).trans <|
    (finSuccEquiv' (⟨a, by omega⟩ : Fin (((a+0)+k)+1))).trans <|
      (Equiv.optionCongr perm).trans <|
        (extendMissing (pos.trans (finCongr size).toEmbedding) (finCongr size c)
          (by
            rintro ⟨x, hx⟩
            exact hc ⟨x, (finCongr size).injective hx⟩)
          (Fintype.card_fin N)).trans (finCongr size.symm)

section liftedPerm

variable {a k N M : ℕ} (perm : Fin ((a+0)+k) ≃ Fin N) (pos : Fin N ↪ Fin M) (size : M = N + 1)
  (c : Fin M) (hc : c ∉ Set.range pos)

/-- The added exogenous input goes to the missed input. -/
theorem liftedPerm_exogenous :
    liftedPerm perm pos size c hc (Fin.castAdd k (Fin.natAdd a (0 : Fin 1))) = c := by
  have h : (finCongr (by omega : (a+1)+k = ((a+0)+k)+1)) (Fin.castAdd k (Fin.natAdd a (0 : Fin 1))) =
      (⟨a, by omega⟩ : Fin (((a+0)+k)+1)) := Fin.ext (by simp)
  simp only [liftedPerm, Equiv.trans_apply, h, finSuccEquiv'_at, Equiv.optionCongr_apply, Option.map_none,
    extendMissing_none]
  exact Fin.ext rfl

/-- An ordinary input of the original chart goes through the old bijection. -/
theorem liftedPerm_ordinary (z : Fin a) :
    liftedPerm perm pos size c hc (Fin.castAdd k (Fin.castAdd 1 z)) =
      pos (perm (Fin.castAdd k (Fin.castAdd 0 z))) := by
  have h : (finCongr (by omega : (a+1)+k = ((a+0)+k)+1)) (Fin.castAdd k (Fin.castAdd 1 z)) =
      Fin.castSucc (Fin.castAdd k (Fin.castAdd 0 z) : Fin ((a+0)+k)) := Fin.ext (by simp)
  have lt : Fin.castSucc (Fin.castAdd k (Fin.castAdd 0 z) : Fin ((a+0)+k)) <
      (⟨a, by omega⟩ : Fin (((a+0)+k)+1)) := by
    rw [Fin.lt_def]
    simp
  simp only [liftedPerm, Equiv.trans_apply, h, finSuccEquiv'_below lt, Equiv.optionCongr_apply, Option.map_some,
    extendMissing_some]
  exact Fin.ext rfl

/-- A free input of the original chart goes through the old bijection. -/
theorem liftedPerm_free (j : Fin k) :
    liftedPerm perm pos size c hc (Fin.natAdd (a+1) j) = pos (perm (Fin.natAdd (a+0) j)) := by
  have h : (finCongr (by omega : (a+1)+k = ((a+0)+k)+1)) (Fin.natAdd (a+1) j) =
      Fin.succ (Fin.natAdd (a+0) j : Fin ((a+0)+k)) := Fin.ext (by simp; omega)
  have le : (⟨a, by omega⟩ : Fin (((a+0)+k)+1)) ≤ Fin.castSucc (Fin.natAdd (a+0) j : Fin ((a+0)+k)) := by
    rw [Fin.le_def]
    simp
  simp only [liftedPerm, Equiv.trans_apply, h, finSuccEquiv'_above le, Equiv.optionCongr_apply, Option.map_some,
    extendMissing_some]
  exact Fin.ext rfl

end liftedPerm

/-- An embedding of `n` points into a set of `n+1` points misses exactly one point. -/
theorem exists_missing_of_size {α : Type} [Fintype α] {n M : ℕ} (f : α ↪ Fin M) (size : M = n + 1)
    (card : Fintype.card α = n) : ∃ c, c ∉ Set.range f ∧ ∀ d, d ∉ Set.range f → d = c := by
  subst size
  exact exists_missing f card

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A passive comparison which adds one ordinary input misses its first ordinary input. -/
theorem Retention.Passive.zero_not_mem {E D : Endpoint source} {q : Retention E D} (pass : q.Passive)
    (h : D.n = E.n + 1) : (Fin.castAdd D.k ⟨0, by omega⟩ : Fin (D.n + D.k)) ∉ Set.range q.position := by
  rintro ⟨i, hi⟩
  rcases Fin.addCases (motive := fun i => (∃ j, i = Fin.castAdd E.k j) ∨ ∃ j, i = Fin.natAdd E.n j)
    (fun j => Or.inl ⟨j, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have v := congrArg Fin.val hi
    simp only [Retention.position, Fin.addCases_left, Fin.coe_castAdd] at v
    have := pass.1 j
    omega
  · have v := congrArg Fin.val hi
    simp only [Retention.position, Fin.addCases_right, Fin.coe_castAdd, Fin.coe_natAdd] at v
    omega

/-- The positions of a comparison as an embedding. -/
def Retention.positionEmbedding {E D : Endpoint source} (q : Retention E D) : Fin (E.n + E.k) ↪ Fin (D.n + D.k) :=
  ⟨q.position, q.position_injective⟩

/-- The same, for the positions as an embedding. -/
theorem Retention.Passive.zero_not_mem_embedding {E D : Endpoint source} {q : Retention E D} (pass : q.Passive)
    (h : D.n = E.n + 1) :
    (Fin.castAdd D.k ⟨0, by omega⟩ : Fin (D.n + D.k)) ∉ Set.range q.positionEmbedding :=
  pass.zero_not_mem h

set_option maxHeartbeats 4000000 in
/-- The layout of a member which replays a block on a realization of its start
with one added ordinary input: the added input is the one exogenous input, and
the records are the records of the block, placed by the realization. The
readings of the free and the bounded records and the old free inputs are given. -/
def Layout.liftedOn {Z I V J K : Endpoint source} {B : Segment Z I V} {r : ℕ} (L : Layout B 0 r)
    {C : Segment Z J K} {p : Retention I J} (out : Retention V K)
    (hJ : J.n = I.n + 1) (hJk : J.k = I.k) (hK : K.n = V.n + 1) (hKk : K.k = V.k)
    (pPass : p.Passive) (outPass : out.Passive) (ret : C.retention = B.retention.compose p)
    (pairs : List.Forall₂ (LiftedReplay source (K.n - V.n) p.free) B.changes C.changes)
    (oldFree : ∀ j, Fin.natAdd K.n (out.free (B.oldFree j)) = Fin.natAdd K.n (C.oldFree j))
    (freeRec : ∀ i j, p.position (L.records i) = Fin.natAdd J.n j →
      ∀ x ∈ K.field.core.realDomain, C.atStart x (p.position (L.records i)) =
        K.field.freeInput x (Fin.cast C.sameFree j))
    (boundedRec : ∀ i j, p.position (L.records i) = Fin.castAdd J.k j →
      C.boundedOutput (p.position (L.records i))) :
    Layout C 1 r where
  perm := liftedPerm L.perm out.positionEmbedding (by omega)
    (Fin.castAdd K.k ⟨0, by omega⟩) (outPass.zero_not_mem_embedding hK)
  old j := by
    refine (liftedPerm_free L.perm out.positionEmbedding _ _ _ j).trans ?_
    rw [L.old j]
    simp only [Retention.positionEmbedding, Function.Embedding.coeFn_mk, Retention.position,
      Fin.addCases_right]
    exact oldFree j
  records := L.records.trans p.positionEmbedding
  exogenous := ⟨fun _ => Fin.castAdd J.k ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩
  added l := by
    rw [ret, Retention.compose_position]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨_, rfl⟩)
      · rintro ⟨y, hy⟩
        have eq := p.position_injective hy
        exact (L.added (L.records i)).mp (Or.inl ⟨i, rfl⟩) ⟨y, eq⟩
      · rintro ⟨y, hy⟩
        exact pPass.zero_not_mem hJ ⟨_, hy⟩
    · intro outside
      by_cases inP : l ∈ Set.range p.position
      · obtain ⟨m, rfl⟩ := inP
        have mOut : m ∉ Set.range B.retention.position := by
          rintro ⟨y, rfl⟩
          exact outside ⟨y, rfl⟩
        rcases (L.added m).mpr mOut with ⟨i, rfl⟩ | ⟨i, _⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact i.elim0
      · obtain ⟨c, hc, uniq⟩ := exists_missing_of_size (n := I.n + I.k) p.positionEmbedding (by omega) (by simp)
        have zero := uniq _ (pPass.zero_not_mem hJ)
        have here := uniq l inP
        exact Or.inr ⟨0, (here.trans zero.symm).symm⟩
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨_, hy⟩
    exact pPass.zero_not_mem hJ ⟨L.records i, hy.symm⟩
  passive i := by
    have i0 : i = 0 := Subsingleton.elim _ _
    subst i0
    show Change.preserves C.changes (InputPlace.ofIndex (Fin.castAdd J.k ⟨0, by omega⟩))
      (InputPlace.ofIndex (liftedPerm L.perm out.positionEmbedding (by omega)
        (Fin.castAdd K.k ⟨0, by omega⟩) (outPass.zero_not_mem_embedding hK) (Fin.castAdd Z.k (Fin.natAdd Z.n (0 : Fin 1)))))
    rw [liftedPerm_exogenous, InputPlace.ofIndex_left, InputPlace.ofIndex_left]
    exact LiftedRetestedChange.preserves_added_ordinary (x := 0) (pairs.imp fun _ _ h => h.1) (by omega)
  free_records i j h := freeRec i j h
  bounded_records i j h := boundedRec i j h

/-- The start of a calculation reads the free inputs of its end exactly. -/
theorem Segment.atStart_free {X J K : Endpoint source} (C : Segment X J K) (x : Space (K.n + K.k))
    (j : Fin J.k) : C.atStart x (Fin.natAdd J.n j) = K.field.freeInput x (Fin.cast C.sameFree j) := by
  rw [Segment.atStart, C.earlier.read_free C.sameFree]
  rfl

/-- The layout of a member which replays a block on a realization of its start
with one added ordinary input; the free records are read exactly. -/
def Layout.lifted {Z I V J K : Endpoint source} {B : Segment Z I V} {r : ℕ} (L : Layout B 0 r)
    {C : Segment Z J K} {p : Retention I J} (out : Retention V K)
    (hJ : J.n = I.n + 1) (hJk : J.k = I.k) (hK : K.n = V.n + 1) (hKk : K.k = V.k)
    (pPass : p.Passive) (outPass : out.Passive) (ret : C.retention = B.retention.compose p)
    (pairs : List.Forall₂ (LiftedReplay source (K.n - V.n) p.free) B.changes C.changes)
    (oldFree : ∀ j, Fin.natAdd K.n (out.free (B.oldFree j)) = Fin.natAdd K.n (C.oldFree j))
    (boundedRec : ∀ i j, p.position (L.records i) = Fin.castAdd J.k j →
      C.boundedOutput (p.position (L.records i))) :
    Layout C 1 r :=
  L.liftedOn out hJ hJk hK hKk pPass outPass ret pairs oldFree
    (fun i j h x _ => by rw [h]; exact C.atStart_free x j) boundedRec

/-- Equal order embeddings between equal sizes agree after the casts. -/
theorem orderEmbedding_heq_apply {a a' c c' : ℕ} (ha : a = a') (hc : c = c') {f : Fin a ↪o Fin c}
    {g : Fin a' ↪o Fin c'} (h : HEq f g) (y : Fin a) : g (Fin.cast ha y) = Fin.cast hc (f y) := by
  subst ha hc
  rw [eq_of_heq h]
  simp

/-- The old free inputs of the replayed member are those of the block, placed by
the comparison of the two ends. -/
theorem Layout.lifted_oldFree {Z I V J K : Endpoint source} {B : Segment Z I V} {C : Segment Z J K}
    {p : Retention I J} {out : Retention V K} (ret : C.retention = B.retention.compose p)
    (ins : out.sameInsertion p) (j : Fin Z.k) :
    Fin.natAdd K.n (out.free (B.oldFree j)) = Fin.natAdd K.n (C.oldFree j) := by
  have h := orderEmbedding_heq_apply B.sameFree C.sameFree ins.2.1 (B.retention.free j)
  show Fin.natAdd K.n (out.free (Fin.cast B.sameFree (B.retention.free j))) =
    Fin.natAdd K.n (Fin.cast C.sameFree (C.retention.free j))
  rw [ret, h]
  rfl

/-- The layout of the replayed member from the comparison of the two ends. -/
def Layout.liftedMember {Z I V J K : Endpoint source} {B : Segment Z I V} {r : ℕ} (L : Layout B 0 r)
    {C : Segment Z J K} {p : Retention I J} (out : Retention V K)
    (hJ : J.n = I.n + 1) (hJk : J.k = I.k) (hK : K.n = V.n + 1) (hKk : K.k = V.k)
    (pPass : p.Passive) (outPass : out.Passive) (ins : out.sameInsertion p)
    (ret : C.retention = B.retention.compose p)
    (pairs : List.Forall₂ (LiftedReplay source (K.n - V.n) p.free) B.changes C.changes)
    (boundedRec : ∀ i j, p.position (L.records i) = Fin.castAdd J.k j →
      C.boundedOutput (p.position (L.records i))) :
    Layout C 1 r :=
  L.lifted out hJ hJk hK hKk pPass outPass ret pairs (Layout.lifted_oldFree ret ins) boundedRec

/-- A replay pairs promotions with promotions, so it has as many. -/
theorem LiftedReplay.promotion_count {e m' k' M K : ℕ} {f : Fin k' ↪o Fin K} {cs : List (Change m' k')}
    {ds : List (Change M K)} (pairs : List.Forall₂ (LiftedReplay source e f) cs ds) :
    (cs.filter Change.isPromotion).length = (ds.filter Change.isPromotion).length := by
  induction pairs with
  | nil => rfl
  | @cons c d cs ds head _ ih =>
    have same : c.isPromotion = d.isPromotion := head.1.2.2.1
    rw [List.filter_cons, List.filter_cons, same]
    split <;> simp [ih]

/-- A replay of changes without restrictions has no restriction. -/
theorem LiftedReplay.noRestriction {e m' k' M K : ℕ} {f : Fin k' ↪o Fin K} {cs : List (Change m' k')}
    {ds : List (Change M K)} (pairs : List.Forall₂ (LiftedReplay source e f) cs ds)
    (none : ∀ c ∈ cs, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l) :
    ∀ l, Change.restrict l ∉ ds := by
  intro l mem
  induction pairs with
  | nil => exact List.not_mem_nil mem
  | @cons c d cs ds head _ ih =>
    rcases List.mem_cons.mp mem with h | h
    · subst h
      have instr : List.Forall₂ (LiftedInstruction source e M K) c.instructions [.restrict l] := head.1.1
      obtain ⟨i, rest, hR, _, eq⟩ := List.forall₂_cons_right_iff.mp instr
      obtain ⟨_, _, _, _, g, _, _, _, _, st, _⟩ := hR
      have hi : i ∈ c.instructions := by rw [eq]; exact List.mem_cons_self
      exact Retention.step_not_restrict st (none c List.mem_cons_self i hi) l rfl
    · exact ih (fun c hc => none c (List.mem_cons_of_mem _ hc)) h

#print axioms extendMissing
#print axioms LiftedReplay.promotion_count
#print axioms LiftedReplay.noRestriction
#print axioms orderEmbedding_heq_apply
#print axioms Layout.lifted_oldFree
#print axioms Layout.liftedMember
#print axioms Segment.atStart_free
#print axioms Layout.lifted
#print axioms Retention.Passive.zero_not_mem
#print axioms Layout.liftedOn
#print axioms liftedPerm_exogenous
#print axioms liftedPerm_ordinary
#print axioms liftedPerm_free
#print axioms exists_missing

end Hilbert16.CleanRoom
