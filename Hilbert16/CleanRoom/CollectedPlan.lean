import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedOrder
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.SeparatedTerms
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # The finite arithmetic before choosing the Taylor depth

Expressions are traversed in operand order. A product with
several exponential factors is first expanded and collected.
Each leaf of the resulting calculation is then corrected as a
whole monomial. The set records the leaf exponents used in this
calculation.
Source: `05-elimination.tex:264–281,283–317,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ}

inductive Plan (known : ℕ → Option (Space m)) : PacketFormula d n m k → Set (Space m) → Prop where
  | base (j) : Plan known (.base j) ∅
  | ordinary (i) : Plan known (.ordinary i) ∅
  | const (a) : Plan known (.const a) ∅
  | monomial (γ) : Plan known (.monomial γ) {γ}
  | add {f g S T} (left : Plan known f S) (right : Plan known g T) :
      Plan known (.add f g) (S ∪ T)
  | mul {f g S T} (sep : LiftRequest.separated f g)
      (left : Plan known f S) (right : Plan known g T) : Plan known (.mul f g) (S ∪ T)
  | deriv (i) {f S} (arg : Plan known f S) : Plan known (.deriv i f) S
  | freeDeriv (i) {f S} (arg : Plan known f S) : Plan known (.freeDeriv i f) S
  | analytic {s G O fs} {S : Fin s → Set (Space m)} (args : ∀ i, Plan known (fs i) (S i)) :
      Plan known (.analytic s G O fs) (⋃ i, S i)
  | distribute {f g S} (many : 2 ≤ ((PacketFormula.mul f g).expose known).factorCount)
      (terms : Plan known ((PacketFormula.mul f g).expose known).collected S) :
      Plan known (.mul f g) S

def within (S : Set (Space m)) (xs : List (Space m)) : Prop :=
  (∀ γ ∈ S, γ ∈ xs) ∧ ∀ γ ∈ xs, exponentOfCoordinates m γ < 0 → γ ∈ S

variable {known : ℕ → Option (Space m)} {S T : Set (Space m)}
  {xs ys : List (Space m)}

theorem within.append (h : within S xs) (l : within T ys) : within (S ∪ T) (xs ++ ys) := by
  constructor
  · intro γ mem
    exact List.mem_append.mpr (Or.imp (h.1 _) (l.1 _) mem)
  · intro γ mem neg
    exact Or.imp (fun a => h.2 _ a neg) (fun a => l.2 _ a neg) (List.mem_append.mp mem)

theorem within.zero : within (∅ : Set (Space m)) [] := by simp [within]

def arranged (known : ℕ → Option (Space m)) (f : PacketFormula d n m k) : Prop :=
  let g := f.expose known
  ∃ S, Plan known f S ∧ within S g.exponents ∧
    ∀ γ ∈ S, g.factorCount ≠ 0 ∨ γ ∈ g.innerExponents

theorem expose_twice (f : PacketFormula d n m k) (known : ℕ → Option (Space m)) :
    (f.expose known).expose known = f.expose known := by
  induction f with
  | base i =>
    rw [expose]
    split <;> simp [expose, *]
  | _ => simp [expose, *]

theorem arranged.add {f g : PacketFormula d n m k} (left : arranged known f)
    (right : arranged known g) : arranged known (.add f g) := by
  obtain ⟨S, hf, lf, af⟩ := left
  obtain ⟨T, hg, rg, ag⟩ := right
  refine ⟨S ∪ T, .add hf hg, ⟨?_, ?_⟩, ?_⟩
  · intro γ mem
    exact mem_exponents_add.mpr (Or.imp (lf.1 _) (rg.1 _) mem)
  · intro γ mem neg
    exact Or.imp (fun a => lf.2 _ a neg) (fun a => rg.2 _ a neg) (mem_exponents_add.mp mem)
  · simp only [expose, factorCount, innerExponents, List.mem_append, Set.mem_union]
    intro γ mem
    rcases mem with l | r
    · rcases af γ l with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
    · rcases ag γ r with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr h)

#print axioms Plan
#print axioms within.append
#print axioms expose_twice
#print axioms arranged.add

end Hilbert16.CleanRoom.PacketFormula
