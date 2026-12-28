import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.Retest.PrefixSupport
/-! # Uniqueness of the affine and promotion extensions

The retained coordinates occupy the specified final block.
On its complement the affine map is the identity and the
log remainder has coefficient zero. Together with the output
base this determines both kinds of change.
Source: `05-elimination.tex:103–115,138–155,254–269,408–418,970–978`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k n m' k' l : ℕ}

theorem RetainedAffine.unique_at_output {σ τ : Fin n ↪ Fin l} {a b : Space n} {c d e : Space l}
    {L : Space n ≃L[ℝ] Space n} {M N : Space l ≃L[ℝ] Space l}
    (left : RetainedAffine σ a b L c e M) (right : RetainedAffine τ a b L d e N)
    (keep : ∀ i, (σ i).val = (l - n) + i.val) (keep' : ∀ i, (τ i).val = (l - n) + i.val) :
    c = d ∧ M = N := by
  obtain rfl : σ = τ := Function.Embedding.ext fun i => Fin.ext ((keep i).trans (keep' i).symm)
  constructor
  · funext j
    by_cases hj : j ∈ range σ
    · obtain ⟨i, rfl⟩ := hj
      exact (left.1 i).1.trans (right.1 i).1.symm
    · exact (left.2.2 _ hj).1.trans (right.2.2 _ hj).1.symm
  · ext x j
    by_cases hj : j ∈ range σ
    · obtain ⟨i, rfl⟩ := hj
      exact (left.2.1 x i).trans (right.2.1 x i).symm
    · exact ((left.2.2 _ hj).2 x).trans ((right.2.2 _ hj).2 x).symm

theorem Promotion.retains.unique {p : Promotion n m k} {q r : Promotion l m' k'}
    {free : Fin k → Fin k'} (left : p.retains q free) (right : p.retains r free)
    (exp : q.exponent = r.exponent) : q = r := by
  have residual : q.residual = r.residual := by
    cases hp : p.residual with
    | free i => rw [retains_free left hp, retains_free right hp]
    | bounded i =>
      obtain ⟨j, hj, hj'⟩ := retains_bounded left hp
      obtain ⟨t, ht, ht'⟩ := retains_bounded right hp
      rw [hj, ht, show j = t from Fin.ext (hj'.trans ht'.symm)]
  obtain ⟨s, c, σ, keep, arg, zero, _⟩ := left
  obtain ⟨s', c', τ, keep', arg', zero', _⟩ := right
  obtain rfl : σ = τ := Function.Embedding.ext fun i => Fin.ext ((keep i).trans (keep' i).symm)
  have rem : q.remainder = r.remainder := by
    funext j
    by_cases hj : j ∈ range σ
    · obtain ⟨i, rfl⟩ := hj
      exact (arg i).trans (arg' i).symm
    · exact (zero j hj).trans (zero' j hj).symm
  have sign := s.symm.trans s'
  have constant := c.symm.trans c'
  cases q
  cases r
  congr

#print axioms RetainedAffine.unique_at_output
#print axioms Promotion.retains.unique

end Hilbert16.CleanRoom
