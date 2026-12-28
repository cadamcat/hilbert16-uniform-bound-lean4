import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InnerPlan
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.ProductExponents
import Hilbert16.CleanRoom.SeparatedTerms
import Hilbert16.CleanRoom.SmallPlan
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.TermPlan
import Hilbert16.Retest.PrefixSupport
/-! # Exact collection before each Taylor replay

Traverse the old formula and its version with named monomials
exposed simultaneously. In a product that needs distribution
all the inner operations have already been treated. The
calculation uses only exponents of the old collected formula,
including each of its negative exponents.
Source: `05-elimination.tex:264–281,283–317,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} {known : ℕ → Option (Space m)} {f g : PacketFormula d n m k}

def arrangedBoth (known : ℕ → Option (Space m)) (f : PacketFormula d n m k) : Prop :=
  arranged known f ∧ arranged known (f.expose known) ∧
  ∀ z ∈ (f.expose known).factorsInOrder, insidePlan known z

theorem arrangedBoth.atom (plain : arranged known f) (expanded : arranged known (f.expose known))
    (single : (f.expose known).factorsInOrder = [f.expose known]) : arrangedBoth known f := by
  refine ⟨plain, expanded, fun z hz => ?_⟩
  have zero := factor_count_zero hz
  rw [single, List.mem_singleton] at hz
  subst z
  exact expanded.to_inside zero (expose_twice _ _)

theorem arrangedBoth.mul (left : arrangedBoth known f) (right : arrangedBoth known g) :
    arrangedBoth known (f.mul g) := by
  have ready : ∀ z ∈ ((f.mul g).expose known).factorsInOrder, insidePlan known z := by
    intro z hz
    exact Or.elim (List.mem_append.mp hz) (left.2.2 z) (right.2.2 z)
  refine ⟨?_, ?_, ready⟩
  · by_cases h : 2 ≤ ((f.mul g).expose known).factorCount
    · exact arranged.distributed h ready
    · apply left.1.small_product right.1
      simp only [expose, factorCount] at h
      omega
  · by_cases h : 2 ≤ ((f.mul g).expose known).factorCount
    · apply arranged.distributed (known := known)
      · rw [expose, expose_twice, expose_twice]
        exact h
      · rw [expose, expose_twice, expose_twice]
        exact ready
    · apply left.2.1.small_product right.2.1
      rw [expose_twice, expose_twice]
      simp only [expose, factorCount] at h
      omega

theorem arrange_both (known : ℕ → Option (Space m))
    (nonneg : ∀ i : Fin d, ∀ γ, known i.val = some γ → 0 ≤ exponentOfCoordinates m γ)
    (f : PacketFormula d n m k) : arrangedBoth known f := by
  induction f with
  | base i =>
    have plain := arranged.base (n := n) (k := k) i (nonneg i)
    cases eq : known i.val with
    | none =>
      have fixed : (PacketFormula.base i : PacketFormula d n m k).expose known = .base i := by
        simp [expose, eq]
      exact arrangedBoth.atom plain (by rw [fixed]; exact plain) (by rw [fixed]; rfl)
    | some γ =>
      refine ⟨plain, ?_, ?_⟩
      · simp only [expose, eq]
        exact arranged.monomial _ _
      · simp [expose, eq, factorsInOrder]
  | ordinary i =>
    have plain : arranged known (.ordinary i : PacketFormula d n m k) :=
      arranged.inner (.ordinary i) (product_zero rfl) within.zero
    exact arrangedBoth.atom plain plain rfl
  | const a =>
    have plain : arranged known (.const a : PacketFormula d n m k) :=
      arranged.inner (.const a) (product_zero rfl) within.zero
    exact arrangedBoth.atom plain plain rfl
  | monomial γ =>
    exact ⟨arranged.monomial known γ, arranged.monomial known γ, by simp [expose, factorsInOrder]⟩
  | add f g hf hg =>
    exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      fun z hz => Or.elim (List.mem_append.mp hz) (hf.2.2 z) (hg.2.2 z)⟩
  | mul f g hf hg => exact hf.mul hg
  | deriv i f hf => exact arrangedBoth.atom (hf.1.deriv i) (hf.2.1.deriv i) rfl
  | freeDeriv i f hf => exact arrangedBoth.atom (hf.1.freeDeriv i) (hf.2.1.freeDeriv i) rfl
  | analytic s G O fs ih =>
    exact arrangedBoth.atom (arranged.analytic G O fun i => (ih i).1)
      (arranged.analytic G O fun i => (ih i).2.1) rfl

theorem plan_exists (known : ℕ → Option (Space m))
    (nonneg : ∀ i : Fin d, ∀ γ, known i.val = some γ → 0 ≤ exponentOfCoordinates m γ)
    (f : PacketFormula d n m k) :
    ∃ S, Plan known f S ∧ within S (f.expose known).exponents := by
  obtain ⟨S, plan, cover, _⟩ := (arrange_both known nonneg f).1
  exact ⟨S, plan, cover⟩

#print axioms arrangedBoth.mul
#print axioms arrange_both
#print axioms plan_exists

end Hilbert16.CleanRoom.PacketFormula
