import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Changes
/-! # Exogenous inputs through a list of coordinate changes

An exogenous input is held fixed until it is consumed. Its position
can change in a permutation. A regular replacement, a scaling or a
thickness consumes the old last coordinate. A promotion also uses
its designated residual. In a block solve the unknowns are newly
adjoined, so the former independent inputs are all retained.
Source: `05-elimination.tex:48–58,84–98,100–118,233–245,254–269`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {α β : Type} {m n k : ℕ}

/-- The fixed list distinguishes a regular change, a visible scale,
a thickness and a promotion, including their limiting coordinates.
Source: `05-elimination.tex:408–423,660–673,970–978`. -/
inductive Shape (m k : ℕ) where
  | affine {n : ℕ} (b c : Space n) (L : Space n ≃L[ℝ] Space n)
  | regular {n : ℕ} (b : Space n) (z w : Space 1)
  | block {n q : ℕ} (b : Space n) (root : Space q)
  | scaling {n : ℕ} (b : Space n) (u : Space 1) (exponent : Space m) (multiplicity : ℕ)
  | thickness {n : ℕ} (b : Space n) (u : Space 1) (exponent : Space m) (power : ℕ)
  | promotion {n : ℕ} (b : Space n) (p : Promotion n m k)
  | restrict (n : ℕ)

def Change.shape : Change m k → Option (Shape m k)
  | .store _ | .select | .narrow .. | .adjust => none
  | .affine b c L => some (.affine b c L)
  | .regular b z w _ => some (.regular b z w)
  | .block _ b root _ _ => some (.block b root)
  | .scaling _ b u ν _ l _ _ => some (.scaling b u ν l)
  | .thickness b u r => some (.thickness b u r.width.exponent r.power)
  | .promotion _ b p _ => some (.promotion b p)
  | .restrict n => some (.restrict n)

/-- Follow one position in chronological order. -/
def Follows (step : α → β → β → Prop) : List α → β → β → Prop
  | [], i, j => i = j
  | a :: as, i, j => ∃ l, step a i l ∧ Follows step as l j

/-- Ordinary and free positions are numbered within their own blocks. -/
inductive InputPlace where
  | ordinary (i : ℕ)
  | free (i : ℕ)
  deriving DecidableEq

namespace InputPlace

def ofIndex (i : Fin (n + k)) : InputPlace :=
  Fin.addCases (fun j => ordinary j.val) (fun j => free j.val) i

@[simp] theorem ofIndex_left (i : Fin n) : ofIndex (Fin.castAdd k i) = ordinary i.val := by
  simp [ofIndex]

@[simp] theorem ofIndex_right (j : Fin k) : ofIndex (Fin.natAdd n j) = free j.val := by
  simp [ofIndex]

def retained (l : ℕ) : InputPlace → Prop
  | ordinary i => i < l
  | free _ => True

def residual : Residual n k → InputPlace
  | .bounded j => ordinary j.val
  | .free j => free j.val

/-- A retained row of the affine coordinate matrix is a projection
onto one coordinate, and the two corresponding origins agree. -/
def affine (b c : Space n) (L : Space n ≃L[ℝ] Space n) (i j : InputPlace) : Prop :=
  (∃ l, i = free l ∧ j = free l) ∨
    ∃ u v : Fin n, i = ordinary u.val ∧ j = ordinary v.val ∧ b u = c v ∧
      (ContinuousLinearMap.proj u : Space n →L[ℝ] ℝ) ∘L L.toContinuousLinearMap =
        ContinuousLinearMap.proj v

end InputPlace

def Shape.keeps : Shape m k → InputPlace → InputPlace → Prop
  | .affine b c L, i, j => InputPlace.affine b c L i j
  | .block (n := l) .., i, j
  | .regular (n := l) .., i, j
  | .scaling (n := l) .., i, j
  | .thickness (n := l) .., i, j
  | .restrict l, i, j => i.retained l ∧ i = j
  | .promotion (n := l) _ p, i, j =>
      i.retained l ∧ i ≠ .residual p.residual ∧ i = j

/-- Scalar storage, narrowing, selection and adjustment leave the
positions unchanged. Only the coordinate changes act on them. -/
def Change.preserves (cs : List (Change m k)) (i j : InputPlace) : Prop :=
  Follows Shape.keeps (cs.filterMap Change.shape) i j

end Hilbert16.CleanRoom
