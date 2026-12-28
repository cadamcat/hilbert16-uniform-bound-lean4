import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-!
# Monomial factors in differentiated formulas

The logarithmic derivative of a dependent scale reads the triangular
row for that scale and those reached along its nonzero coefficients.
Free scales contribute no row. Keep this finite set for each current
generator, even when the number of powers occurring in an expression
depends on its Taylor depth.
-/

set_option autoImplicit false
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

theorem own_row {F : FlagSignature m k} {γ : Space m} {i : Fin m}
    (dep : i ∉ range F.freeNode) (active : γ i ≠ 0) : F.coefficient i ∈ rows F γ := by
  classical
  exact List.mem_map.mpr ⟨i, List.mem_filter.mpr
    ⟨List.mem_finRange _, decide_eq_true ⟨dep, i, active, .refl⟩⟩, rfl⟩

open Classical in
/-- Relative comparisons are made only for inverted divisors.
A nonnegative-order monomial and its independent jets are kept
whole, even under several differentiations. The large factors of
a formal product rule are not separate divisors.
Source: `05-elimination.tex:178–182,283–306,452–461,523–525`. -/
def costs (F : FlagSignature m k) (γ : Space m) : List (Space m) :=
  if exponentOfCoordinates m γ < 0 then -γ :: rows F γ else []

/-- Collect opposing exponential factors before charging a
generator, also inside analytic arguments and jets. -/
def factors (F : FlagSignature m k) (f : PacketFormula d n m k) : List (Space m) :=
  f.exponents.flatMap (costs F)

open PacketFormula

theorem whole_jet {d : ℕ} {F : FlagSignature m k} {γ : Space m}
    (order : 0 ≤ exponentOfCoordinates m γ) (j : Fin n) :
    factors F (PacketFormula.deriv j (.monomial γ) : PacketFormula d n m k) = [] := by
  simp [factors,exponents,products,innerExponents,costs,exponentOfCoordinates_zero,
    not_lt.mpr order]

theorem inverted_jet {d : ℕ} {F : FlagSignature m k} {γ : Space m} {i : Fin m}
    (neg : exponentOfCoordinates m γ < 0)
    (dep : i ∉ range F.freeNode) (active : γ i ≠ 0) (j : Fin n) :
    F.coefficient i ∈ factors F
      (PacketFormula.deriv j (.monomial γ) : PacketFormula d n m k) := by
  apply List.mem_flatMap.mpr
  refine ⟨γ, by simp [exponents,products,innerExponents], ?_⟩
  rw [costs,ite_eq_left neg]
  exact List.mem_cons_of_mem _ (own_row dep active)

/-- A signed exponential with a regular ordinary prefactor.
The growing factor in its expanded derivative is absorbed in
the net nonnegative monomial.
Source: `05-elimination.tex:178–182,283–293,523–525`. -/
theorem expanded_jet {F : FlagSignature m k} {γ ν : Space m}
    (order : 0 ≤ exponentOfCoordinates m (γ + ν)) (j : Fin n) :
    let b : PacketFormula d n m k :=
      .analytic 1 (fun z => Complex.exp (z 0)) Set.univ (fun _ => .ordinary j)
    let f := PacketFormula.mul (.mul (.mul (.const (-1)) b) (.monomial γ)) (.monomial ν)
    factors F f = [] ∧ ∀ a ∈ f.exponents, 0 ≤ exponentOfCoordinates m a := by
  simp [factors,exponents,products,joinTerm,innerExponents,costs,List.ofFn_succ,
    exponentOfCoordinates_zero,not_lt.mpr order,order]

theorem opposite {F : FlagSignature m k} (γ : Space m) :
    factors F (PacketFormula.mul (.monomial γ) (.monomial (-γ)) :
      PacketFormula d n m k) = [] := by
  simp [factors,exponents,products,joinTerm,innerExponents,costs,exponentOfCoordinates_zero]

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

/-- Multiplicities in an individual flattened expression can grow
without changing the family of generators.
Source: `05-elimination.tex:419–423,668–671`. -/
def generated (generators : Finset (Space m)) (γ : Space m) : Prop :=
  γ ∈ AddSubmonoid.closure (generators : Set (Space m))

/-- Both sides are tested at current backgrounds.
Source: `05-elimination.tex:69–82,118–131,283–293`. -/
def moderate (γ : Space m) (scale : ℕ → Space m) (r : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ᶠ a in atTop,
    let g := Real.exp (-(∑ i, γ i * scale a i))
    r a ^ N ≤ g ∧ r a ^ N ≤ g⁻¹

end Factors

#print axioms Factors.whole_jet
#print axioms Factors.inverted_jet
#print axioms Factors.expanded_jet
#print axioms Factors.opposite

end Hilbert16.CleanRoom
