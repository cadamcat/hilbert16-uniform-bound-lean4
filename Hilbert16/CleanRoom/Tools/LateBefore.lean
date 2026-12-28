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
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.FrontRows
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.Retest.PrefixSupport
/-! # Corrections which follow a late operation, along a closed pairing

A list of operations whose every correction follows an operation outside every
front run, or a list read after such an operation. After the first pair, a
closed pairing carries this to the new chart: the partner of a correction is a
correction, the partner of a late operation is late, the quiet operations are
no corrections, and the pairing keeps the order. A change with a shape holds a
late operation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,233–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Every correction of the list follows a late operation of the list, or
`seen`: a late operation before the list. -/
def Instruction.LateBefore (seen : Prop) (l : List Instruction) : Prop :=
  ∀ k : ℕ, l[k]? = some Instruction.adjust → seen ∨ ∃ k' < k, ∃ i : Instruction, l[k']? = some i ∧ i.Late

theorem Instruction.LateBefore.cons_iff {s : Prop} {i : Instruction} {l : List Instruction} :
    Instruction.LateBefore s (i :: l) ↔ (i = .adjust → s) ∧ Instruction.LateBefore (s ∨ i.Late) l := by
  constructor
  · intro h
    refine ⟨fun e => ?_, fun k hk => ?_⟩
    · rcases h 0 (by simp [e]) with hs | ⟨k', hk', _⟩
      · exact hs
      · omega
    · rcases h (k+1) (by simpa using hk) with hs | ⟨k', hk', j, hj, late⟩
      · exact Or.inl (Or.inl hs)
      · cases k' with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact Or.inl (Or.inr late)
        | succ k'' => exact Or.inr ⟨k'', by omega, j, by simpa using hj, late⟩
  · rintro ⟨h0, hl⟩ k hk
    cases k with
    | zero => exact Or.inl (h0 (by simpa using hk))
    | succ k' =>
      rcases hl k' (by simpa using hk) with (hs | late) | ⟨k'', hk'', j, hj, late⟩
      · exact Or.inl hs
      · exact Or.inr ⟨0, by omega, i, rfl, late⟩
      · exact Or.inr ⟨k''+1, by omega, j, by simpa using hj, late⟩

theorem Instruction.LateBefore.mono {s t : Prop} (st : s → t) {l : List Instruction}
    (h : Instruction.LateBefore s l) : Instruction.LateBefore t l :=
  fun k hk => (h k hk).imp_left st

/-- After a late operation, every list qualifies. -/
theorem Instruction.LateBefore.of_seen {s : Prop} (hs : s) {l : List Instruction} :
    Instruction.LateBefore s l :=
  fun _ _ => Or.inl hs

/-- A list without corrections qualifies. -/
theorem Instruction.LateBefore.of_no_adjust {s : Prop} {l : List Instruction}
    (h : ∀ i ∈ l, i ≠ .adjust) : Instruction.LateBefore s l :=
  fun _ hk => absurd rfl (h _ (List.mem_of_getElem? hk))

/-- A qualifying list followed by anything qualifies once a late operation
stood before its end. -/
theorem Instruction.LateBefore.append {s : Prop} {l₁ : List Instruction} (l₂ : List Instruction)
    (h : Instruction.LateBefore s l₁) (seen : s ∨ ∃ i ∈ l₁, i.Late) :
    Instruction.LateBefore s (l₁ ++ l₂) := by
  intro k hk
  by_cases lt : k < l₁.length
  · rw [List.getElem?_append_left lt] at hk
    rcases h k hk with hs | ⟨k', hk', j, hj, late⟩
    · exact Or.inl hs
    · exact Or.inr ⟨k', hk', j, by rw [List.getElem?_append_left (by omega)]; exact hj, late⟩
  · rcases seen with hs | ⟨j, hj, late⟩
    · exact Or.inl hs
    · obtain ⟨k', hk', e⟩ := List.getElem_of_mem hj
      refine Or.inr ⟨k', by omega, j, ?_, late⟩
      rw [List.getElem?_append_left hk', List.getElem?_eq_getElem hk', e]

/-- In a qualifying list, a correction is preceded by a late operation of the
list, or `seen`. -/
theorem Instruction.LateBefore.get {s : Prop} {l : List Instruction} (h : Instruction.LateBefore s l) (k : ℕ)
    (hk : l[k]? = some .adjust) : s ∨ ∃ k' < k, ∃ i, l[k']? = some i ∧ i.Late :=
  h k hk

/-- A step maps a correction only from a correction. -/
theorem Retention.step.adjust_right {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (h : g.step i j) (hj : j = .adjust) : i = .adjust := by
  subst hj
  rcases h with ⟨_, -, h⟩ | ⟨_, _, _, _, -, h, -⟩ | ⟨_, _, -, h⟩ | ⟨_, _, _, _, -, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, -, h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  all_goals first | exact h | cases h

/-- A step maps a late operation to a late operation. -/
theorem Retention.step.late {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (h : g.step i j) (hi : i.Late) : j.Late := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, -⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, -⟩ | ⟨_, _, _, _, rfl, rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨fun h => h, fun h => Instruction.noConfusion h⟩
    | exact hi
    | exact absurd trivial hi.1
    | exact absurd rfl hi.2

/-- A quiet operation is no correction. -/
theorem Retention.quietWithNames.ne_adjust {X D : Endpoint source} {p : Retention X D} {i : Instruction}
    (h : p.quietWithNames i) : i ≠ .adjust := by
  rintro rfl
  exact h.1

/-- After the first pair, a closed pairing carries the late corrections of the
old operations to the new ones. -/
theorem Retention.ClosedPairs.lateBefore {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {last strict : Bool} :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    Retention.ClosedPairs p s false last xs ys strict → ∀ {sx sy : Prop}, (sx → sy) →
      Instruction.LateBefore sx (xs.map Position.instruction) →
      Instruction.LateBefore sy (ys.map Position.instruction)
  | _, _, .nil, _, _, _, _ => fun _ hk => by simp at hk
  | _, _, .pair _ _ _ _ _ _ st _ rest, _, _, h, hl => by
    obtain ⟨hx, restX⟩ := Instruction.LateBefore.cons_iff.mp hl
    exact Instruction.LateBefore.cons_iff.mpr ⟨fun e => h (hx (st.2.2.1.adjust_right e)),
      rest.lateBefore (Or.imp h st.2.2.1.late) restX⟩
  | _, _, .quiet extra _ rest, _, _, h, hl =>
    Instruction.LateBefore.cons_iff.mpr
      ⟨fun e => absurd e extra.ne_adjust, rest.lateBefore (fun e => Or.inl (h e)) hl⟩

/-- A closed pairing gives a late partner to every late old operation. -/
theorem Retention.ClosedPairs.late_mem {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    (pairs : Retention.ClosedPairs p s front last xs ys strict) {x : Position source (X.n+X.k)} (hx : x ∈ xs)
    (late : x.instruction.Late) : ∃ y ∈ ys, y.instruction.Late := by
  obtain ⟨_, _, _, _, y, _, _, _, eqy, _, _, step, _, _⟩ := pairs.split x hx
  exact ⟨y, by rw [eqy]; simp, step.2.2.1.late late⟩

/-- A change with a shape holds a late operation. -/
theorem Change.late_of_shape {m k : ℕ} (c : Change m k) (h : c.shape ≠ none) :
    ∃ i ∈ c.instructions, i.Late := by
  cases c <;> simp_all [Change.shape, Change.instructions, Replacement.regular, Replacement.thickness,
    Replacement.withFresh, Replacement.system, Replacement.promotion, Instruction.Late, Instruction.Front]

#print axioms Instruction.LateBefore.cons_iff
#print axioms Instruction.LateBefore.append
#print axioms Instruction.LateBefore.get
#print axioms Retention.step.adjust_right
#print axioms Retention.step.late
#print axioms Retention.ClosedPairs.lateBefore
#print axioms Retention.ClosedPairs.late_mem
#print axioms Change.late_of_shape

end Hilbert16.CleanRoom
