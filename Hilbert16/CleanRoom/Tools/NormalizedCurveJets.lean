import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Field
/-! # The chain rule for a normalized transverse Taylor jet -/

set_option autoImplicit false
noncomputable section

open Filter Set Function
open scoped Topology ContDiff

namespace Hilbert16.CleanRoom

/-- A partition into singleton parts is the atomic partition, since
its ordered increasing enumeration is the identity. -/
theorem orderedFinpartition_eq_atomic_of_singletons {j : ℕ} (c : OrderedFinpartition j)
    (single : ∀ i, c.partSize i = 1) : c = OrderedFinpartition.atomic j := by
  have count : ∑ i, c.partSize i = j := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr c.equivSigma
  have length : c.length = j := by simpa [single] using count
  rcases c with ⟨len,partSize,positive,emb,mono,order,disjoint,cover⟩
  change len = j at length
  subst len
  have part : partSize = fun _ => 1 := funext single
  subst partSize
  change StrictMono (fun i : Fin j => emb i ⟨0,Nat.zero_lt_one⟩) at order
  have map : (fun i : Fin j => emb i ⟨0,Nat.zero_lt_one⟩) = id := order.eq_id
  have equal : emb = fun i _ => i := by
    funext i z
    have same : z = ⟨0,Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    rw [same]
    exact congrFun map i
  subst emb
  rfl

/-- If the lower scalar has a prescribed normalized derivative jet
and the inner transverse curve has only its linear jet surviving at
that width, the chain rule gives the corresponding normalized jet
of the composite. Higher-order terms have a nonsingleton part,
whose normalized derivative tends to zero. -/
theorem normalized_iteratedDeriv_comp
    (f g : ℕ → ℝ → ℝ) (σ : ℕ → ℝ) (p j : ℕ) (hj : j ≤ p)
    (pos : ∀ a, 0 < σ a)
    (fSmooth : ∀ a, ContDiffAt ℝ j (f a) (g a 0))
    (gSmooth : ∀ a, ContDiffAt ℝ j (g a) 0)
    (γ : ℕ → ℝ) (c : ℝ)
    (outer : ∀ q ≤ j, Tendsto (fun a => iteratedDeriv q (f a) (g a 0) / σ a ^ (p-q)) atTop (𝓝 (γ q)))
    (inner : ∀ q, 0 < q → q ≤ j →
      Tendsto (fun a => iteratedDeriv q (g a) 0 / σ a) atTop (𝓝 (if q=1 then c else 0))) :
    Tendsto (fun a => iteratedDeriv j (f a ∘ g a) 0 / σ a ^ p) atTop (𝓝 (γ j * c ^ j)) := by
  classical
  let term (part : OrderedFinpartition j) (a : ℕ) :=
    (iteratedDeriv part.length (f a) (g a 0) / σ a ^ (p-part.length)) *
      ∏ i, iteratedDeriv (part.partSize i) (g a) 0 / σ a
  have exactJet (a : ℕ) : iteratedDeriv j (f a ∘ g a) 0 / σ a ^ p = ∑ part, term part a := by
    rw [iteratedDeriv_comp_eq_sum_orderedFinpartition (fSmooth a) (gSmooth a) le_rfl,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro part _
    have length : part.length ≤ p := part.length_le.trans hj
    have factor : (∏ i : Fin part.length, σ a) = σ a ^ part.length := by simp
    simp only [term,Finset.prod_div_distrib,factor]
    rw [div_mul_div_comm,← pow_add,Nat.sub_add_cancel length]
  let lim (part : OrderedFinpartition j) := γ part.length * ∏ i, if part.partSize i=1 then c else 0
  have each (part : OrderedFinpartition j) : Tendsto (term part) atTop (𝓝 (lim part)) := by
    exact (outer part.length part.length_le).mul
      (tendsto_finsetProd _ fun i _ => inner (part.partSize i) (part.partSize_pos i) (part.partSize_le i))
  have total : Tendsto (fun a => ∑ part : OrderedFinpartition j, term part a) atTop (𝓝 (∑ part, lim part)) :=
    tendsto_finsetSum _ fun part _ => each part
  have limEq : ∑ part : OrderedFinpartition j, lim part = γ j * c ^ j := by
    have one : ∀ part : OrderedFinpartition j, part ≠ OrderedFinpartition.atomic j → lim part = 0 := by
      intro part ne
      have ex : ∃ i, part.partSize i ≠ 1 := by
        by_contra absent
        push_neg at absent
        exact ne (orderedFinpartition_eq_atomic_of_singletons part absent)
      obtain ⟨i,hi⟩ := ex
      have zero : ∏ i : Fin part.length, (if part.partSize i=1 then c else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      simp only [lim,zero,mul_zero]
    rw [Finset.sum_eq_single (OrderedFinpartition.atomic j)]
    · simp [lim,OrderedFinpartition.atomic]
    · intro part _ ne
      exact one part ne
    · simp
  rw [limEq] at total
  exact total.congr fun a => (exactJet a).symm

#print axioms orderedFinpartition_eq_atomic_of_singletons
#print axioms normalized_iteratedDeriv_comp

end Hilbert16.CleanRoom
