import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Factors
/-! # The triangular differential along a bounded residual

Only a used row can appear when differentiating the exponent.
Among those rows only the last node of the conversion chain can
have an explicit background derivative. By descending induction
the rows outside the chain have zero scale derivative.
Source: `02-flags.tex:159–188`, `05-elimination.tex:138–175,352–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k l n N : ℕ} {F : FlagSignature m k} {p : Promotion l m k}
  {node : Fin n ↪o Fin m} {a : ℕ → Space N} {U : Set (Space N)} {ξ : Fin N}
  {b : Fin m → Space N → ℝ} {ν z g d : Space m}

/-- The differential equations at a fixed ordinary input, with
all independent free coordinates fixed. -/
def FlagDifferential (F : FlagSignature m k) (z g d : Space m) : Prop :=
  (∀ j, d (F.freeNode j) = 0) ∧
  ∀ i, i ∉ range F.freeNode →
    d i = z i * ((∑ t, F.coefficient i t * d t) + g i)

theorem noBackgroundEdge.along {f : Space N → ℝ} (h : noBackgroundEdge a U ξ f)
    {x : ℕ → Space N} {s : ℕ → ℕ} (ht : Tendsto s atTop atTop)
    (inside : ∀ᶠ i in atTop, x i ∈ U)
    (near : Tendsto (fun i => x i - a (s i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, fderiv ℝ f (x i) (Pi.single ξ 1) = 0 := by
  obtain ⟨r, hr, fixed⟩ := h
  filter_upwards [ht.eventually fixed, inside, near.norm.eventually
    (gt_mem_nhds (show ‖(0 : Space N)‖ < r by simpa))] with i hi hx hd
  exact hi _ hx (by rwa [dist_eq_norm])

theorem soleChain.background_rows (h : soleChain F p node a U ξ b True)
    {j : Fin l} (bounded : p.residual = .bounded j)
    {x : ℕ → Space N} {s : ℕ → ℕ} (ht : Tendsto s atTop atTop)
    (inside : ∀ᶠ i in atTop, x i ∈ U)
    (near : Tendsto (fun i => x i - a (s i)) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, ∀ i, Factors.used F p.exponent i →
      fderiv ℝ (b i) (x t) (Pi.single ξ 1) ≠ 0 →
        ∃ last, i = node last ∧ last.val + 1 = n := by
  refine eventually_all.mpr fun i => ?_
  by_cases fixed : noBackgroundEdge a U ξ (b i)
  · filter_upwards [fixed.along ht inside near] with t eq _ ne
    exact (ne eq).elim
  exact Eventually.of_forall fun _ used _ => h.2.2.2.2 trivial j bounded i used fixed

theorem Factors.used.next {i j : Fin m} (used : Factors.used F ν i)
    (edge : F.coefficient i j ≠ 0) (dep : j ∉ range F.freeNode) : Factors.used F ν j := by
  obtain ⟨hi, t, ht, path⟩ := used
  exact ⟨dep, t, ht, path.tail ⟨hi, edge⟩⟩

theorem FlagDifferential.dependent_of_ne (h : FlagDifferential F z g d)
    {i : Fin m} (ne : d i ≠ 0) : i ∉ range F.freeNode := by
  rintro ⟨j, rfl⟩
  exact ne (h.1 j)

theorem soleChain.off_chain (h : soleChain F p node a U ξ b True)
    (eq : FlagDifferential F z g d)
    (last : ∀ i, Factors.used F p.exponent i → g i ≠ 0 →
      ∃ last, i = node last ∧ last.val + 1 = n)
    (i : Fin m) (used : Factors.used F p.exponent i) (off : i ∉ range node) :
    d i = 0 := by
  suffices ∀ r : ℕ, ∀ t : Fin m, m ≤ t.val + r →
      Factors.used F p.exponent t → t ∉ range node → d t = 0 from
    this m i (by omega) used off
  intro r
  induction r with
  | zero => intro t ht; omega
  | succ r ih =>
    intro t ht active away
    have hg : g t = 0 := by
      by_contra ng
      obtain ⟨u, hu, _⟩ := last t active ng
      exact away ⟨u, hu.symm⟩
    rw [eq.2 t active.1, hg, add_zero]
    suffices (∑ j, F.coefficient t j * d j) = 0 by rw [this, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases edge : F.coefficient t j = 0
    · rw [edge, zero_mul]
    by_cases zero : d j = 0
    · rw [zero, mul_zero]
    have lt : t < j := lt_of_not_ge (fun le => edge (F.triangular t j le))
    have skip : j ∉ range node := by
      rintro ⟨u, rfl⟩
      obtain ⟨v, hv, _⟩ := h.2.1 t active u edge
      exact away ⟨v, hv.symm⟩
    exact (zero (ih j (by omega) (active.next edge (eq.dependent_of_ne zero)) skip)).elim

#print axioms noBackgroundEdge.along
#print axioms soleChain.background_rows
#print axioms Factors.used.next
#print axioms soleChain.off_chain

end Hilbert16.CleanRoom
