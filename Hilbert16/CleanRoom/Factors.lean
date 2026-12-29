import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.StoredFactors
/-!
# Monomial factors in differentiated formulas

The logarithmic derivative of a dependent scale reads the triangular
row for that scale and those reached along its nonzero coefficients.
Free scales contribute no row. Keep this finite set for each current
generator, even when the number of powers occurring in an expression
depends on its Taylor depth.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k n d : ℕ}

namespace Factors

/-- Edges used by differentiation of the triangular relations.
Source: `04-calculus.tex:315–354`, `05-elimination.tex:156–167`. -/
def edge (F : FlagSignature m k) (i j : Fin m) : Prop :=
  i ∉ range F.freeNode ∧ F.coefficient i j ≠ 0

def used (F : FlagSignature m k) (γ : Space m) (j : Fin m) : Prop :=
  j ∉ range F.freeNode ∧ ∃ i, γ i ≠ 0 ∧ Relation.ReflTransGen (edge F) i j

open Classical in
/-- Each row contributes the monomial multiplying the exponential
of a bounded background in the scale formula. Source:
`05-elimination.tex:156–173,264–269,975–979`. -/
def rows (F : FlagSignature m k) (γ : Space m) : List (Space m) :=
  ((List.finRange m).filter fun j => decide (used F γ j)).map F.coefficient

open Classical in
/-- Relative comparisons are made only for inverted divisors.
A nonnegative-order monomial and its independent jets are kept
whole, even under several differentiations. The large factors of
a formal product rule are not separate divisors.
Source: `05-elimination.tex:178–182,283–306,452–461,523–525`. -/
def costs (F : FlagSignature m k) (γ : Space m) : List (Space m) :=
  if exponentOfCoordinates m γ < 0 then -γ :: rows F γ else []

open PacketFormula

/-- A width contributes its monomial and the factors of every
triangular derivative. Unit operations have their own lists. -/
def width (F : FlagSignature m k) (γ : Space m) : List (Space m) :=
  γ :: rows F γ

/-- A structural width requires the sensitivity estimates of the
width itself, independently of any divisions by its components. -/
def widthCosts (F : FlagSignature m k) : Change m k → List (Space m)
  | .scaling _ _ _ γ .. => width F γ
  | .promotion _ _ p _ => width F p.exponent
  | .thickness _ _ r => width F r.width.exponent
  | _ => []

/-- Collect the monomials of an actual store at the moment it
is evaluated. Slot references are read from the preceding
instructions, also inside a simultaneous square.
Source: `05-elimination.tex:264–281,283–314,452–461,668–671`. -/
def charge (F : FlagSignature m k) (ps : List Instruction) : Instruction → List (Space m)
  | .absorb (m := M) f =>
      if h : M = m then
        (f.exposed ps).exponents.flatMap fun γ => costs F (γ ∘ Fin.cast h.symm)
      else []
  | _ => []

def scan (F : FlagSignature m k) (ps : List Instruction) : List Instruction → List (Space m)
  | [] => []
  | a :: rest => charge F ps a ++ scan F (ps ++ [a]) rest

def change (F : FlagSignature m k) (ps : List Instruction) (c : Change m k) : List (Space m) :=
  widthCosts F c ++ scan F ps c.instructions

/-- All charges for this suffix are evaluated after its actual
initial prefix. Each later equation sees exactly the earlier
stores, regardless of structural grouping. -/
def inventory (F : FlagSignature m k) (ps : List Instruction) :
    List (Change m k) → List (Space m)
  | [] => []
  | c :: cs => change F ps c ++ inventory F (ps ++ c.instructions) cs

/-- Both sides are tested at current backgrounds.
Source: `05-elimination.tex:69–82,118–131,283–293`. -/
def moderate (γ : Space m) (scale : ℕ → Space m) (r : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ᶠ a in atTop,
    let g := Real.exp (-(∑ i, γ i * scale a i))
    r a ^ N ≤ g ∧ r a ^ N ≤ g⁻¹

end Factors

end Hilbert16.CleanRoom
