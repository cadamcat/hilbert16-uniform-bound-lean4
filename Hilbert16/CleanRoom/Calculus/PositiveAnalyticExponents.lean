import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-! # Prefix and last coordinates of exponent vectors

The exponent vectors of the next layer are additively the pairs of a prefix and a last real
coordinate. A lexicographically positive vector of the next layer has a nonnegative prefix, and
its prefix is zero only when its last coordinate is positive.
Source: `03-separation.tex:62–76`; `04-calculus.tex:245–285`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Hilbert16.Blueprint

theorem exponentCoordinates_zero_eq (m : ℕ) :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    (exponentCoordinates_ofCoordinates m (0 : Space m))

theorem exponentCoordinates_add_eq (m : ℕ) (x y : Retest.FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have h1 : ofLex (x + y) = ofLex x + ofLex y := ofLex_add _ _
    have hfst : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := by
      rw [h1]
      rfl
    have hsnd : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := by
      rw [h1]
      rfl
    simp only [exponentCoordinates, hfst, hsnd, ih]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Pi.add_apply]

theorem exponentOfCoordinates_add_eq (m : ℕ) (x y : Space m) :
    exponentOfCoordinates m (x + y) =
      exponentOfCoordinates m x + exponentOfCoordinates m y := by
  apply (exponentCoordinateEquiv m).symm.injective
  change exponentCoordinates m (exponentOfCoordinates m (x + y)) =
    exponentCoordinates m (exponentOfCoordinates m x + exponentOfCoordinates m y)
  rw [exponentCoordinates_add_eq, exponentCoordinates_ofCoordinates,
    exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates]

theorem exponentOfCoordinates_eq_zero_iff (m : ℕ) (x : Space m) :
    exponentOfCoordinates m x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have := congrArg (exponentCoordinates m) h
    rwa [exponentCoordinates_ofCoordinates, exponentCoordinates_zero_eq] at this
  · rintro rfl
    exact exponentOfCoordinates_zero m

/-- The prefix of an exponent vector of the next layer. -/
def prefixProjection (j : ℕ) : Retest.FlagExponent (j + 1) →+ Retest.FlagExponent j where
  toFun l := exponentOfCoordinates j (Fin.init (exponentCoordinates (j + 1) l))
  map_zero' := by
    rw [exponentCoordinates_zero_eq]
    exact exponentOfCoordinates_zero j
  map_add' x y := by
    rw [exponentCoordinates_add_eq]
    exact exponentOfCoordinates_add_eq j _ _

/-- The last coordinate of an exponent vector of the next layer. -/
def lastExponent (j : ℕ) : Retest.FlagExponent (j + 1) →+ ℝ where
  toFun l := exponentCoordinates (j + 1) l (Fin.last j)
  map_zero' := by
    rw [exponentCoordinates_zero_eq]
    rfl
  map_add' x y := by
    rw [exponentCoordinates_add_eq]
    rfl

/-- The exponent vector of a child: a prefix followed by a last coordinate. -/
def childExponent (j : ℕ) (α : Space j) (c : ℝ) : Retest.FlagExponent (j + 1) :=
  exponentOfCoordinates (j + 1) (Fin.snoc α c)

theorem prefixProjection_childExponent (j : ℕ) (α : Space j) (c : ℝ) :
    prefixProjection j (childExponent j α c) = exponentOfCoordinates j α := by
  change exponentOfCoordinates j (Fin.init (exponentCoordinates (j + 1)
    (exponentOfCoordinates (j + 1) (Fin.snoc α c)))) = _
  rw [exponentCoordinates_ofCoordinates, Fin.init_snoc]

theorem lastExponent_childExponent (j : ℕ) (α : Space j) (c : ℝ) :
    lastExponent j (childExponent j α c) = c := by
  change exponentCoordinates (j + 1) (exponentOfCoordinates (j + 1) (Fin.snoc α c))
    (Fin.last j) = c
  rw [exponentCoordinates_ofCoordinates, Fin.snoc_last]

theorem childExponent_coordinates (j : ℕ) (α : Space j) (c : ℝ) :
    exponentCoordinates (j + 1) (childExponent j α c) = Fin.snoc α c :=
  exponentCoordinates_ofCoordinates _ _

/-- Every exponent vector of the next layer is the child of its prefix at its last coordinate. -/
theorem eq_childExponent (j : ℕ) (l : Retest.FlagExponent (j + 1)) :
    l = childExponent j (exponentCoordinates j (prefixProjection j l)) (lastExponent j l) := by
  apply (exponentCoordinateEquiv (j + 1)).symm.injective
  change exponentCoordinates (j + 1) l = exponentCoordinates (j + 1)
    (exponentOfCoordinates (j + 1) (Fin.snoc (exponentCoordinates j
      (exponentOfCoordinates j (Fin.init (exponentCoordinates (j + 1) l))))
      (exponentCoordinates (j + 1) l (Fin.last j))))
  rw [exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates, Fin.snoc_init_self]

/-- Two exponent vectors of the next layer with the same prefix and last coordinate agree. -/
theorem eq_of_prefix_last {j : ℕ} {l l' : Retest.FlagExponent (j + 1)}
    (hp : prefixProjection j l = prefixProjection j l') (hc : lastExponent j l = lastExponent j l') :
    l = l' := by
  rw [eq_childExponent j l, eq_childExponent j l', hp, hc]

theorem exponentOfCoordinates_cons (j : ℕ) (a : ℝ) (v : Space j) :
    exponentOfCoordinates (j + 1) (Fin.cons a v) = toLex (a, exponentOfCoordinates j v) := by
  change toLex ((Fin.cons a v : Space (j + 1)) 0,
    exponentOfCoordinates j (Fin.tail (Fin.cons a v : Space (j + 1)))) = _
  rw [Fin.cons_zero, Fin.tail_cons]

theorem space_eq_zero_iff (j : ℕ) (α : Space (j + 1)) : α = 0 ↔ α 0 = 0 ∧ Fin.tail α = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, ht⟩
    rw [← Fin.cons_self_tail α, h0, ht]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- **Positivity of a child exponent.** -/
theorem childExponent_pos_iff (j : ℕ) (α : Space j) (c : ℝ) :
    0 < childExponent j α c ↔ 0 < exponentOfCoordinates j α ∨ (α = 0 ∧ 0 < c) := by
  induction j with
  | zero =>
    have hα : α = 0 := Subsingleton.elim _ _
    have hE : ∀ v : Space 0, ¬ ((0 : Retest.FlagExponent 0) < exponentOfCoordinates 0 v) :=
      fun v => lt_irrefl _
    have hsn : (Fin.snoc α c : Space 1) 0 = c := Fin.snoc_last (α := fun _ => ℝ) c α
    change (toLex (0, 0) : ℝ ×ₗ Retest.FlagExponent 0) < toLex ((Fin.snoc α c : Space 1) 0,
      exponentOfCoordinates 0 (Fin.tail (Fin.snoc α c : Space 1))) ↔ _
    rw [hsn]
    simp only [Prod.Lex.toLex_lt_toLex]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact Or.inr ⟨hα, h⟩
      · exact absurd h (hE _)
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (hE α)
      · exact Or.inl h
  | succ j ih =>
    have hsnoc : (Fin.snoc α c : Space (j + 2)) = Fin.cons (α 0) (Fin.snoc (Fin.tail α) c) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    have hα : exponentOfCoordinates (j + 1) α = toLex (α 0, exponentOfCoordinates j (Fin.tail α)) := by
      conv_lhs => rw [← Fin.cons_self_tail α]
      exact exponentOfCoordinates_cons j _ _
    have hchild : childExponent (j + 1) α c =
        toLex (α 0, childExponent j (Fin.tail α) c) := by
      unfold childExponent
      rw [hsnoc]
      exact exponentOfCoordinates_cons (j + 1) _ _
    rw [hchild, hα]
    change (toLex (0, 0) : ℝ ×ₗ Retest.FlagExponent (j + 1)) <
        toLex (α 0, childExponent j (Fin.tail α) c) ↔
      (toLex (0, 0) : ℝ ×ₗ Retest.FlagExponent j) <
        toLex (α 0, exponentOfCoordinates j (Fin.tail α)) ∨ (α = 0 ∧ 0 < c)
    simp only [Prod.Lex.toLex_lt_toLex]
    rw [ih, space_eq_zero_iff]
    constructor
    · rintro (h | ⟨h0, h | ⟨ht, hc⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h0, h⟩)
      · exact Or.inr ⟨⟨h0.symm, ht⟩, hc⟩
    · rintro ((h | ⟨h0, h⟩) | ⟨⟨h0, ht⟩, hc⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h0, Or.inl h⟩
      · exact Or.inr ⟨h0.symm, Or.inr ⟨ht, hc⟩⟩

/-- A positive exponent vector of the next layer with a nonzero prefix has a positive prefix. -/
theorem prefixProjection_pos {j : ℕ} {l : Retest.FlagExponent (j + 1)} (hl : 0 < l)
    (hne : prefixProjection j l ≠ 0) : 0 < prefixProjection j l := by
  rw [eq_childExponent j l, childExponent_pos_iff, exponentOfCoordinates_coordinates] at hl
  rcases hl with h | ⟨h0, _⟩
  · exact h
  · exfalso
    apply hne
    have := congrArg (exponentOfCoordinates j) h0
    rwa [exponentOfCoordinates_coordinates, exponentOfCoordinates_zero] at this

/-- A positive exponent vector of the next layer with a zero prefix has a positive last
coordinate. -/
theorem lastExponent_pos {j : ℕ} {l : Retest.FlagExponent (j + 1)} (hl : 0 < l)
    (h0 : prefixProjection j l = 0) : 0 < lastExponent j l := by
  rw [eq_childExponent j l, childExponent_pos_iff, exponentOfCoordinates_coordinates, h0] at hl
  rcases hl with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

/-- The packet label of a child is the label of its child exponent. -/
theorem child_label_eq {m : ℕ} (j : Fin m) (α : Space j.val) (c : ℝ) :
    PacketLabel.child j α c = (⟨⟨j.val + 1, by omega⟩,
      exponentCoordinates (j.val + 1) (childExponent j.val α c)⟩ : PacketLabel m) := by
  rw [childExponent_coordinates]
  rfl

#print axioms childExponent_pos_iff
#print axioms eq_childExponent

end Hilbert16.CleanRoom.PositiveAnalytic
