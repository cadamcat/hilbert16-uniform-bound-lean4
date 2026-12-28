import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.SeparatedTerms
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.TermPlan
import Hilbert16.Retest.PrefixSupport
/-! # The fresh arithmetic inside derivatives and analytic arguments

The outer term of a jet or an analytic operation has exponent
zero. Each argument receives its own arithmetic, retaining all
required divisors even under repeated differentiations.
Source: `05-elimination.tex:264–281,283–317,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d s : ℕ} {known : ℕ → Option (Space m)} {f : PacketFormula d n m k}
  {S : Set (Space m)}

theorem arranged.inner (plan : Plan known f S)
    (opaqueTerm : ∀ a ∈ (f.expose known).products, a.1 = 0)
    (cover : within S (f.expose known).innerExponents) : arranged known f := by
  refine ⟨S, plan, ⟨fun γ h => List.mem_append_right _ (cover.1 γ h), ?_⟩,
    fun γ h => .inr (cover.1 γ h)⟩
  intro γ mem neg
  rcases List.mem_append.mp mem with outer | inner
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp outer
    rw [opaqueTerm a ha, exponentOfCoordinates_zero] at neg
    exact (lt_irrefl _ neg).elim
  · exact cover.2 γ inner neg

theorem arranged.deriv (i : Fin n) (arg : arranged known f) :
    arranged known (.deriv i f) := by
  obtain ⟨S, plan, cover, _⟩ := arg
  exact arranged.inner (.deriv i plan) (product_zero rfl) cover

theorem arranged.freeDeriv (i : Fin k) (arg : arranged known f) :
    arranged known (.freeDeriv i f) := by
  obtain ⟨S, plan, cover, _⟩ := arg
  exact arranged.inner (.freeDeriv i plan) (product_zero rfl) cover

theorem arranged.analytic {fs : Fin s → PacketFormula d n m k}
    (G : ComplexSpace s → ℂ) (O : Set (ComplexSpace s)) (args : ∀ i, arranged known (fs i)) :
    arranged known (.analytic s G O fs) := by
  choose S plan cover _ using args
  refine arranged.inner (.analytic plan) (product_zero rfl) ⟨?_, ?_⟩
  · intro γ mem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp mem
    rw [expose, innerExponents]
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, (cover i).1 γ hi⟩
  · intro γ mem neg
    rw [expose, innerExponents] at mem
    obtain ⟨l, hl, hγ⟩ := List.mem_flatten.mp mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact Set.mem_iUnion.mpr ⟨i, (cover i).2 γ hγ neg⟩

theorem arranged.to_inside (h : arranged known f) (zero : f.factorCount = 0)
    (fixed : f.expose known = f) : insidePlan known f := by
  obtain ⟨S, hf, cover, charged⟩ := h
  rw [fixed] at cover charged
  exact ⟨zero, S, hf, fun γ hγ => (charged γ hγ).resolve_left (not_not.mpr zero),
    fun γ mem => cover.2 γ (List.mem_append_right _ mem)⟩

theorem arranged.monomial (known : ℕ → Option (Space m)) (γ : Space m) :
    arranged known (.monomial γ : PacketFormula d n m k) := by
  refine ⟨{γ}, .monomial _, ?_, ?_⟩
  · simp [within, exponents, expose, products, innerExponents]
  · exact fun _ _ => .inl Nat.one_ne_zero

theorem arranged.base (i : Fin d)
    (nonneg : ∀ γ, known i.val = some γ → 0 ≤ exponentOfCoordinates m γ) :
    arranged known (.base i : PacketFormula d n m k) := by
  refine ⟨∅, .base _, ⟨fun _ h => False.elim h, ?_⟩, fun _ h => False.elim h⟩
  intro γ mem neg
  rw [expose] at mem
  cases eq : known i.val with
  | none =>
    simp [eq, exponents, products, innerExponents] at mem
    rw [mem, exponentOfCoordinates_zero] at neg
    exact (lt_irrefl _ neg).elim
  | some δ =>
    simp [eq, exponents, products, innerExponents] at mem
    rw [mem] at neg
    exact (not_lt_of_ge (nonneg δ eq) neg).elim

#print axioms arranged.deriv
#print axioms arranged.freeDeriv
#print axioms arranged.analytic
#print axioms arranged.to_inside
#print axioms arranged.base

end Hilbert16.CleanRoom.PacketFormula
