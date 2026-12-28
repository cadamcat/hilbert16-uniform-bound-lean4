import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Bounded
import Hilbert16.Blueprint.Controls
/-!
# Finite nets of bounded images
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

/-
Proof sketch:
The closure of `f '' S` is compact (proper space, bounded), hence totally
bounded; `f '' S` itself is totally bounded, so `Metric.finite_approx_of_totallyBounded`
(or `totallyBounded_iff_subset`) gives a finite `t ⊆ f '' S` with
`f '' S ⊆ ⋃ y ∈ t, ball y δ`. Choose preimages in `S` of the points of `t`
and enumerate them by `Fin n` (`Finite.exists_equiv_fin` / `Set.Finite.fin_embedding`).
-/
/-- A bounded image has a finite net of points of the set.
Source: compactness of bounded sets in finite dimension. -/
theorem exists_finite_net {α E : Type*} [PseudoMetricSpace E] [ProperSpace E] (S : Set α)
    (f : α → E) (hb : Bornology.IsBounded (f '' S)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (xs : Fin n → α), (∀ i, xs i ∈ S) ∧ ∀ x ∈ S, ∃ i, dist (f x) (f (xs i)) < δ := by
  have htb : TotallyBounded (f '' S) :=
    TotallyBounded.subset subset_closure hb.isCompact_closure.totallyBounded
  obtain ⟨t, hts, htf, htcover⟩ := Metric.finite_approx_of_totallyBounded htb δ hδ
  have : Finite t := htf
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  have hpre : ∀ i : Fin n, ∃ x ∈ S, f x = (e.symm i : E) := fun i => hts (e.symm i).2
  let xs : Fin n → α := fun i => (hpre i).choose
  refine ⟨n, xs, fun i => (hpre i).choose_spec.1, fun x hx => ?_⟩
  have hfx : f x ∈ f '' S := mem_image_of_mem f hx
  have hcov := htcover hfx
  simp only [mem_iUnion, mem_ball] at hcov
  obtain ⟨y, hyt, hydist⟩ := hcov
  let i : Fin n := e ⟨y, hyt⟩
  refine ⟨i, ?_⟩
  have hxi : f (xs i) = y := by
    have hspec := (hpre i).choose_spec.2
    have hei : (e.symm i : E) = y := congr_arg Subtype.val (e.symm_apply_apply ⟨y, hyt⟩)
    exact hspec.trans hei
  rw [hxi]
  exact hydist

end Hilbert16.BoxKernels
