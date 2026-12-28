import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.Retest.PrefixSupport
/-! # Corrections after selections, read along a list

Read a list of operations from the left, recording whether the last operation
other than a product cut was a selection. Every correction of the list follows
a selection up to cuts exactly when this record holds at every correction,
starting without a selection. A replay keeps the kind of every operation, so a
replay with further selections and cuts only keeps the record wherever the old
list has it: a further selection sets it and a further cut leaves it. A closed
pairing without quiet stores replays a list of changes in this way.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,233–262,654–656`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Instruction

/-- Whether the last operation other than a product cut is a selection, after
one more operation. -/
def armedAfter (armed : Bool) : Instruction → Bool
  | .select => true
  | .narrow .. => armed
  | _ => false

/-- The record after a list of operations. -/
def armedAfterList (armed : Bool) (is : List Instruction) : Bool :=
  is.foldl (fun a i => i.armedAfter a) armed

/-- Every correction of the list comes when the last operation other than a cut
was a selection, starting from the given record. -/
def ArmedCorrections : Bool → List Instruction → Prop
  | _, [] => True
  | armed, i :: is => (i = .adjust → armed = true) ∧ ArmedCorrections (i.armedAfter armed) is

/-- Two operations of the same kind for the record. -/
def SameKind (i j : Instruction) : Prop :=
  (∀ a, j.armedAfter a = i.armedAfter a) ∧ (j = .adjust ↔ i = .adjust)

theorem armedAfter_mono {a b : Bool} (h : a = true → b = true) (i : Instruction) :
    i.armedAfter a = true → i.armedAfter b = true := by
  cases i <;> simp_all [armedAfter]

theorem armedAfterList_cons (a : Bool) (i : Instruction) (is : List Instruction) :
    armedAfterList a (i :: is) = armedAfterList (i.armedAfter a) is := rfl

theorem armedAfterList_mono {a b : Bool} (h : a = true → b = true) :
    ∀ is : List Instruction, armedAfterList a is = true → armedAfterList b is = true
  | [] => h
  | i :: is => armedAfterList_mono (armedAfter_mono h i) is

theorem ArmedCorrections.append {a : Bool} :
    ∀ {xs ys : List Instruction}, ArmedCorrections a (xs ++ ys) ↔
      ArmedCorrections a xs ∧ ArmedCorrections (armedAfterList a xs) ys
  | [], _ => by simp [ArmedCorrections, armedAfterList]
  | x :: xs, ys => by
    have ih := ArmedCorrections.append (a := x.armedAfter a) (xs := xs) (ys := ys)
    simp only [List.cons_append, ArmedCorrections, armedAfterList_cons, ih, and_assoc]

/-- A stronger record keeps the corrections armed. -/
theorem ArmedCorrections.mono {a b : Bool} (h : a = true → b = true) :
    ∀ {is : List Instruction}, ArmedCorrections a is → ArmedCorrections b is
  | [], _ => trivial
  | i :: _, ⟨now, rest⟩ =>
    ⟨fun hi => h (now hi), ArmedCorrections.mono (armedAfter_mono h i) rest⟩

/-- A list without corrections has its corrections armed. -/
theorem ArmedCorrections.of_no_adjust {a : Bool} :
    ∀ {is : List Instruction}, (∀ i ∈ is, i ≠ .adjust) → ArmedCorrections a is
  | [], _ => trivial
  | i :: _, h => ⟨fun hi => absurd hi (h i (by simp)), ArmedCorrections.of_no_adjust
      (fun j hj => h j (by simp [hj]))⟩

/-- A selection followed by a correction arms the correction. -/
theorem ArmedCorrections.select_adjust (a : Bool) : ArmedCorrections a [.select, .adjust] :=
  ⟨fun h => Instruction.noConfusion h, ⟨fun _ => rfl, trivial⟩⟩

/-- At a correction of an armed list, a selection stands before it with only cuts
between, or the record was set at the start with only cuts before. -/
theorem ArmedCorrections.before :
    ∀ {a : Bool} {is : List Instruction}, ArmedCorrections a is → ∀ j : ℕ, is[j]? = some .adjust →
      (∃ j' : ℕ, j' < j ∧ is[j']? = some .select ∧
        ∀ t : ℕ, j' < t → t < j → ∃ c : Instruction, is[t]? = some c ∧ c.IsCut) ∨
      (a = true ∧ ∀ t : ℕ, t < j → ∃ c : Instruction, is[t]? = some c ∧ c.IsCut)
  | _, [], _, j, h => by simp at h
  | a, i :: is, ⟨now, rest⟩, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inr ⟨now h, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | a, i :: is, ⟨_, rest⟩, j+1, h => by
    rw [List.getElem?_cons_succ] at h
    rcases ArmedCorrections.before rest j h with ⟨j', lt, sel, cuts⟩ | ⟨armed, cuts⟩
    · refine Or.inl ⟨j'+1, by omega, by rwa [List.getElem?_cons_succ], fun t h₁ h₂ => ?_⟩
      obtain ⟨t', rfl⟩ : ∃ t', t = t'+1 := ⟨t-1, by omega⟩
      rw [List.getElem?_cons_succ]
      exact cuts t' (by omega) (by omega)
    · cases i
      case select =>
        refine Or.inl ⟨0, by omega, rfl, fun t h₁ h₂ => ?_⟩
        obtain ⟨t', rfl⟩ : ∃ t', t = t'+1 := ⟨t-1, by omega⟩
        rw [List.getElem?_cons_succ]
        exact cuts t' (by omega)
      case narrow =>
        refine Or.inr ⟨armed, fun t ht => ?_⟩
        rcases t with _ | t'
        · exact ⟨_, rfl, trivial⟩
        · rw [List.getElem?_cons_succ]
          exact cuts t' (by omega)
      all_goals exact absurd armed (by simp [armedAfter])

/-- A list armed from no selection has every correction after a selection up to
cuts. -/
theorem ArmedCorrections.upToCuts {is : List Instruction} (h : ArmedCorrections false is) :
    SelectsBeforeCorrectionsUpToCuts is := by
  intro j hj
  rcases h.before j hj with ok | ⟨bad, _⟩
  · exact ok
  · cases bad

/-- Operations of the same kind keep the record, more strongly where it is
stronger. -/
theorem ArmedCorrections.of_forall₂ {a b : Bool} (h : a = true → b = true) :
    ∀ {xs ys : List Instruction}, List.Forall₂ SameKind xs ys → ArmedCorrections a xs →
      ArmedCorrections b ys ∧ (armedAfterList a xs = true → armedAfterList b ys = true)
  | [], [], .nil, _ => ⟨trivial, h⟩
  | x :: xs, y :: ys, .cons ⟨same, adj⟩ rest, ⟨now, armed⟩ => by
    have h' : x.armedAfter a = true → y.armedAfter b = true := by
      rw [same b]
      exact armedAfter_mono h x
    obtain ⟨ok, fin⟩ := ArmedCorrections.of_forall₂ h' rest armed
    exact ⟨⟨fun hy => h (now (adj.mp hy)), ok⟩, fin⟩

/-- A replayed operation is of the same kind. -/
theorem _root_.Hilbert16.CleanRoom.Retention.step_sameKind {E D : Endpoint source} {p : Retention E D}
    {i j : Instruction} (h : p.step i j) : SameKind i j := by
  rcases h with ⟨_,hi',hj⟩ | ⟨_,_,_,_,hi',hj,_⟩ | ⟨_,_,hi',hj⟩ |
    ⟨_,_,_,_,hi',hj,_⟩ | ⟨_,_,_,_,_,_,_,_,_,hi',hj,_⟩ |
    ⟨_,_,_,_,hi',hj,_,_⟩ | ⟨hi',hj⟩ | ⟨hi',hj⟩
  all_goals
    subst hi'
    subst hj
    exact ⟨fun _ => rfl, by simp⟩

end Instruction

open Instruction

namespace Retention.PairedPaths

variable {m₀ k₀ m₁ k₁ : ℕ} {R : Change m₀ k₀ → Change m₁ k₁ → Prop}

/-- A replay of changes with further selections and cuts keeps the record of
the old list, more strongly where it is stronger. -/
theorem armed (hR : ∀ c d, R c d → List.Forall₂ SameKind c.instructions d.instructions) :
    ∀ {cs : List (Change m₀ k₀)} {ds : List (Change m₁ k₁)},
      Retention.PairedPaths R Change.SelectOrCut cs ds → ∀ {a b : Bool}, (a = true → b = true) →
      ArmedCorrections a (cs.flatMap Change.instructions) →
      ArmedCorrections b (ds.flatMap Change.instructions) ∧
        (armedAfterList a (cs.flatMap Change.instructions) = true →
          armedAfterList b (ds.flatMap Change.instructions) = true)
  | [], [], .nil, _, _, h, _ => ⟨trivial, h⟩
  | c :: cs, d :: ds, .pair r rest, a, b, h, arm => by
    rw [List.flatMap_cons, ArmedCorrections.append] at arm
    obtain ⟨ok₁, fin₁⟩ := ArmedCorrections.of_forall₂ h (hR c d r) arm.1
    obtain ⟨ok₂, fin₂⟩ := armed hR rest fin₁ arm.2
    refine ⟨?_, ?_⟩
    · rw [List.flatMap_cons, ArmedCorrections.append]
      exact ⟨ok₁, ok₂⟩
    · rw [List.flatMap_cons, List.flatMap_cons]
      simp only [armedAfterList, List.foldl_append]
      exact fin₂
  | cs, d :: ds, .quiet q rest, a, b, h, arm => by
    have one : ∃ j, d.instructions = [j] ∧ j ≠ .adjust ∧ ∀ x, (x = true → j.armedAfter x = true) := by
      cases d <;> simp_all [Change.SelectOrCut, Change.instructions, armedAfter]
    obtain ⟨j, hj, nadj, keep⟩ := one
    have h' : a = true → j.armedAfter b = true := fun ha => keep b (h ha)
    obtain ⟨ok, fin⟩ := armed hR rest h' arm
    refine ⟨?_, ?_⟩
    · rw [List.flatMap_cons, hj, List.singleton_append]
      exact ⟨fun e => absurd e nadj, ok⟩
    · rw [List.flatMap_cons, hj, List.singleton_append]
      exact fin

/-- Pairs read at indices: an increasing assignment of the old entries to new
ones, with every other new entry extra. -/
theorem of_index {α β : Type*} {R : α → β → Prop} {Q : β → Prop} :
    ∀ (ys : List β) (xs : List α) (σ : ℕ → ℕ),
      (∀ i j, i < j → j ≤ xs.length → σ i < σ j) → σ xs.length = ys.length →
      (∀ i x, xs[i]? = some x → ∃ y, ys[σ i]? = some y ∧ R x y) →
      (∀ j y, ys[j]? = some y → (∀ i < xs.length, σ i ≠ j) → Q y) →
      Retention.PairedPaths R Q xs ys
  | [], [], _, _, _, _, _ => .nil
  | [], x :: xs, σ, mono, last, _, _ => by
    have := mono 0 (xs.length+1) (by omega) le_rfl
    simp only [List.length_cons, List.length_nil] at last
    omega
  | y :: ys, xs, σ, mono, last, pairs, extra => by
    by_cases first : ∃ x xs', xs = x :: xs' ∧ σ 0 = 0
    · obtain ⟨x, xs', rfl, zero⟩ := first
      obtain ⟨y', hy', r⟩ := pairs 0 x rfl
      rw [zero, List.getElem?_cons_zero, Option.some.injEq] at hy'
      subst hy'
      have pos : ∀ i, i < xs'.length+1 → 0 < σ (i+1) := by
        intro i hi
        have := mono 0 (i+1) (by omega) (by simp; omega)
        omega
      refine .pair r (of_index ys xs' (fun i => σ (i+1) - 1) ?_ ?_ ?_ ?_)
      · intro i j hij hj
        have h₁ := mono (i+1) (j+1) (by omega) (by simp; omega)
        have h₂ := pos i (by omega)
        omega
      · simp only [List.length_cons] at last
        have := pos xs'.length (by omega)
        omega
      · intro i x' hx'
        obtain ⟨y'', hy'', r'⟩ := pairs (i+1) x' (by rwa [List.getElem?_cons_succ])
        have hp := pos i (by have := (List.getElem?_eq_some_iff.mp hx').1; omega)
        obtain ⟨t, ht⟩ : ∃ t, σ (i+1) = t+1 := ⟨σ (i+1) - 1, by omega⟩
        refine ⟨y'', ?_, r'⟩
        rw [ht, List.getElem?_cons_succ] at hy''
        rw [ht, Nat.add_sub_cancel]
        exact hy''
      · intro j y'' hy'' none
        refine extra (j+1) y'' (by rwa [List.getElem?_cons_succ]) ?_
        intro i hi e
        rcases i with _ | i
        · omega
        · exact none i (by simp at hi; omega) (by omega)
    · have pos : ∀ i, i ≤ xs.length → 0 < σ i := by
        intro i hi
        rcases xs with _ | ⟨x, xs'⟩
        · simp only [List.length_nil, Nat.le_zero] at hi
          subst hi
          simp only [List.length_nil, List.length_cons] at last
          omega
        · have zero : σ 0 ≠ 0 := fun h => first ⟨x, xs', rfl, h⟩
          rcases i with _ | i
          · omega
          · have := mono 0 (i+1) (by omega) hi
            omega
      refine .quiet (extra 0 y rfl (fun i hi e => by have := pos i hi.le; omega))
        (of_index ys xs (fun i => σ i - 1) ?_ ?_ ?_ ?_)
      · intro i j hij hj
        have h₁ := mono i j hij hj
        have h₂ := pos i (by omega)
        omega
      · simp only [List.length_cons] at last
        omega
      · intro i x hx
        obtain ⟨y'', hy'', r⟩ := pairs i x hx
        have hp := pos i (by have := (List.getElem?_eq_some_iff.mp hx).1; omega)
        obtain ⟨t, ht⟩ : ∃ t, σ i = t+1 := ⟨σ i - 1, by omega⟩
        refine ⟨y'', ?_, r⟩
        rw [ht, List.getElem?_cons_succ] at hy''
        rw [ht, Nat.add_sub_cancel]
        exact hy''
      · intro j y'' hy'' none
        refine extra (j+1) y'' (by rwa [List.getElem?_cons_succ]) ?_
        intro i hi e
        exact none i hi (by omega)

end Retention.PairedPaths

/-- A lifted replay keeps the kind of every operation. -/
theorem LiftedReplay.sameKind {e m₀ k₀ m₁ k₁ : ℕ} {f : Fin k₀ ↪o Fin k₁} {c : Change m₀ k₀}
    {d : Change m₁ k₁} (h : LiftedReplay source e f c d) :
    List.Forall₂ Instruction.SameKind c.instructions d.instructions :=
  h.1.1.imp fun _ _ ⟨_,_,_,_,_,_,_,_,_,step,_⟩ => Retention.step_sameKind step

/-- The changes of a replay through a closed pairing without quiet stores are
the old ones, lifted, with further selections and cuts. -/
theorem Retention.ReplayedAlong.paired {X I E J K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}
    {q : Retention I J} {B : Segment X I E} {C : Segment X J K} {σ : ℕ → ℕ}
    (h : p.ReplayedAlong s q B C σ) (quiet : p.NoQuietStores) :
    Retention.PairedPaths (LiftedReplay source (K.n-E.n) q.free) Change.SelectOrCut B.changes C.changes := by
  obtain ⟨mono, last, pairs, _, extra⟩ := h
  refine Retention.PairedPaths.of_index C.changes B.changes σ mono last ?_ ?_
  · intro i x hx
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hj, r, _⟩ := pairs i hi
    exact ⟨C.changes[σ i], List.getElem?_eq_getElem hj, r⟩
  · intro j y hy none
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
    obtain ⟨qc, z, hz, one, names⟩ := extra j hj none
    have noWrite := quiet z (List.mem_of_getElem? hz) names
    revert qc one
    cases C.changes[j] <;> intro qc one
    case store f =>
      simp only [Change.instructions, List.cons.injEq, and_true] at one
      rw [← one] at noWrite
      simp [Instruction.writesSlot] at noWrite
    all_goals trivial

#print axioms Instruction.ArmedCorrections.append
#print axioms Instruction.ArmedCorrections.mono
#print axioms Instruction.ArmedCorrections.of_no_adjust
#print axioms Instruction.ArmedCorrections.before
#print axioms Instruction.ArmedCorrections.upToCuts
#print axioms Instruction.ArmedCorrections.of_forall₂
#print axioms Retention.step_sameKind
#print axioms Retention.PairedPaths.armed
#print axioms Retention.PairedPaths.of_index
#print axioms LiftedReplay.sameKind
#print axioms Retention.ReplayedAlong.paired

end Hilbert16.CleanRoom
