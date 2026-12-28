import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorSets
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MatchLeaves
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PositionStore
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SeparatedTerms
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # The polynomial equations after a stored operand

These equations use constants, independent ordinary inputs
and the stored operand. They do not need a further collection
of inverse factors. Keep each occurrence of the designated
slot, including every power in a thickness equation.
Source: `05-elimination.tex:254–269,319–332,710–724,917–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace LiftRequest

variable {T : Type} {m n k e r order accuracy pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U W R.mode.fresh} {slot : ℕ → ℕ} {f : U.Expression} {g : W.Expression}

/-- The arithmetic tree of a replacement reads the same constants,
the corresponding ordinary inputs and the assigned later slots.
Source: `05-elimination.tex:254–269,319–332`. -/
inductive PolynomialPair {d n m k d' n' m' k' : ℕ}
    (start : ℕ) (coord : Fin n ↪ Fin n') (slot : ℕ → ℕ) :
    PacketFormula d n m k → PacketFormula d' n' m' k' → Prop where
  | base {i : Fin d} {j : Fin d'} (late : start < i.val)
      (read : slot i.val = j.val) : PolynomialPair start coord slot (.base i) (.base j)
  | ordinary (i : Fin n) : PolynomialPair start coord slot (.ordinary i) (.ordinary (coord i))
  | const (a : ℝ) : PolynomialPair start coord slot (.const a) (.const a)
  | add {f g u v} (left : PolynomialPair start coord slot f u)
      (right : PolynomialPair start coord slot g v) :
      PolynomialPair start coord slot (.add f g) (.add u v)
  | mul {f g u v} (left : PolynomialPair start coord slot f u)
      (right : PolynomialPair start coord slot g v) :
      PolynomialPair start coord slot (.mul f g) (.mul u v)

abbrev EquationPair (R : LiftRequest X I L) (p : CommonInputs U W R.mode.fresh)
    (slot : ℕ → ℕ) (f : U.Expression) (g : W.Expression) : Prop :=
  PolynomialPair J.d p.ordinary slot f g

namespace EquationPair

theorem charged (eq : R.EquationPair p slot f g) : R.coveredFormula g := by
  induction eq with
  | base => exact coveredFormula.base
  | ordinary => exact coveredFormula.ordinary
  | const => exact coveredFormula.const
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem plain (eq : R.EquationPair p slot f g) :
    f.factorCount = 0 ∧ Stage.wellFormed W.slots W.anchors g := by
  induction eq with
  | base | ordinary | const => exact ⟨rfl, trivial⟩
  | add _ _ h₁ h₂ | mul _ _ h₁ h₂ =>
    exact ⟨by rw [PacketFormula.factorCount, h₁.1, h₂.1], h₁.2, h₂.2⟩

theorem nonnegative (eq : R.EquationPair p slot f g) :
    let a := f.exposed U.instructions
    a.innerExponents = [] ∧ ∀ t ∈ a.products, 0 ≤ exponentOfCoordinates U.m t.1 := by
  dsimp only [PacketFormula.exposed]
  induction eq with
  | @base i j _ _ =>
    cases h : Factors.named U.m U.instructions i.val with
    | none => simp [PacketFormula.expose, h, PacketFormula.innerExponents, PacketFormula.products,
        exponentOfCoordinates_zero]
    | some γ => simp [PacketFormula.expose, h, PacketFormula.innerExponents, PacketFormula.products,
        U.named_order i γ h]
  | ordinary | const =>
    simp [PacketFormula.expose, PacketFormula.innerExponents, PacketFormula.products,
      exponentOfCoordinates_zero]
  | add _ _ left right =>
    refine ⟨by simp only [PacketFormula.expose, PacketFormula.innerExponents, left.1, right.1,
      List.append_nil], fun t ht => ?_⟩
    exact Or.elim (List.mem_append.mp ht) (left.2 t) (right.2 t)
  | mul _ _ left right =>
    refine ⟨by simp only [PacketFormula.expose, PacketFormula.innerExponents, left.1, right.1,
      List.append_nil], fun t ht => ?_⟩
    rw [PacketFormula.expose, PacketFormula.products] at ht
    obtain ⟨a, ha, rest⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp rest
    simp only [PacketFormula.joinTerm, exponent_sum]
    exact add_nonneg (left.2 _ ha) (right.2 _ hb)

theorem matched (eq : R.EquationPair p slot f g)
    (V : Segment X I E) (τ : ℕ → ℕ) (agree : ∀ i ≤ U.d, τ i = slot i) :
    R.matchedFormula V τ pw order accuracy p f g
      {γ | γ ∈ (f.exposed U.instructions).exponents ∧ exponentOfCoordinates U.m γ < 0} := by
  have empty : {γ | γ ∈ (f.exposed U.instructions).exponents ∧ exponentOfCoordinates U.m γ < 0} =
      (∅ : Set (Space U.m)) := by
    refine Set.Subset.antisymm ?_ (Set.empty_subset _)
    rintro γ ⟨mem, neg⟩
    rw [PacketFormula.exponents, eq.nonnegative.1, List.append_nil] at mem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    exact False.elim (neg.not_ge (eq.nonnegative.2 a ha))
  rw [empty]
  clear empty
  induction eq with
  | @base i j _ read => exact matchedFormula.base ((agree _ (Nat.le_of_lt_succ i.isLt)).trans read)
  | ordinary i => exact matchedFormula.ordinary i
  | const a => exact matchedFormula.const a
  | add _ _ left right => simpa only [Set.empty_union] using left.add right
  | mul one two left right =>
    change R.EquationPair p slot _ _ at one
    change R.EquationPair p slot _ _ at two
    simpa only [Set.empty_union] using left.mul (PacketFormula.separated_of_small (by
      rw [one.plain.1, two.plain.1]; decide)) right

#print axioms charged
#print axioms plain
#print axioms nonnegative
#print axioms matched

end EquationPair
end LiftRequest
end Hilbert16.CleanRoom
