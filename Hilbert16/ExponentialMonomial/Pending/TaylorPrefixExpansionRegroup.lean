import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorExpansionCoefficientStability
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesCoefficientValues
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Regrouping a finite band expansion into the actual Taylor children -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The finite band expansion with the actual support-dependent child depth.
Source: 04-calculus.tex:292–303,315–346. -/
def prefixExpansion (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M : ℝ) : TaylorSeries m (j.val + 1) :=
  (prefixTerms C γ sign j α).flatMap fun τ =>
    BandExpansion.expandTerm F
      (coreChildren C sign j.val j.isLt
        (M + coreKidShift C sign j.val j.isLt τ)) j.isLt M τ

/- Source: 04-calculus.tex:245–277,292–303,315–346.
Regroup the finite expansion by exponent. For each original term compare
its evaluated coefficient at c<M with the expansion at childCutoff c;
both cutoffs exceed c, and each actual child budget includes coreKidShift.
Sum those stable coefficients over the original prefix terms, retaining
all multiplicities. The canonical child set is left-finite below M.
An absent canonical child has an empty coefficient list and contributes
zero; coefficients with zero evaluated value need not be removed.
-/
private theorem coeffAt_flatMap {d : ℕ} (c : ℝ) {α : Type} (xs : List α)
    (f : α → TaylorSeries m d) :
    TaylorSeries.coeffAt c (xs.flatMap f) =
      xs.flatMap (fun a => TaylorSeries.coeffAt c (f a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp [List.flatMap_cons, TaylorSeries.coeffAt_append, ih]

private theorem list_sum_flatMap {α β : Type} [AddCommMonoid β] (xs : List α)
    (f : α → List β) :
    (xs.flatMap f).sum = (xs.map fun a => (f a).sum).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, ih]

private theorem list_sum_map_congr {α β : Type} [AddCommMonoid β] (xs : List α)
    (f g : α → β) (h : ∀ a, f a = g a) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [h a, ih]

private theorem coefficientValue_flatMap {d : ℕ} (v : TermValuation m d) (c : ℝ)
    {α : Type} (xs : List α) (f : α → TaylorSeries m d) :
    TaylorSeries.coefficientValue v c (xs.flatMap f) =
      (xs.flatMap fun a =>
        ((TaylorSeries.coeffAt c (f a)).map fun τ => TaylorTerm.value v τ)).sum := by
  unfold TaylorSeries.coefficientValue
  rw [coeffAt_flatMap]
  rw [List.map_flatMap]

private theorem coefficientValue_eq_zero_of_not_mem_support {d : ℕ}
    (v : TermValuation m d) (c : ℝ) (x : TaylorSeries m d)
    (hc : c ∉ (x.map Prod.fst).toFinset) :
    TaylorSeries.coefficientValue v c x = 0 := by
  unfold TaylorSeries.coefficientValue TaylorSeries.coeffAt
  have hfilter : x.filter (fun p : ℝ × TaylorTerm m d => decide (p.1 = c)) = [] := by
    by_contra hn
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hn
    have hp' := List.mem_filter.mp hp
    have hpc : p.1 = c := of_decide_eq_true hp'.2
    apply hc
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨p, hp'.1, by simp [hpc]⟩
  simp [hfilter]

private theorem prefixExpansion_coefficientValue_eq_childTermsAt
    (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (M : ℝ) (v : TermValuation m (j.val + 1)) (c : ℝ)
    (hc : c < M) :
    TaylorSeries.coefficientValue v c (prefixExpansion C γ sign j α M) =
      ((childTermsAt C γ sign j α c).map fun τ => TaylorTerm.value v τ).sum := by
  unfold prefixExpansion childTermsAt BandExpansion.childTerms
  rw [coefficientValue_flatMap, list_sum_flatMap, List.map_flatMap, list_sum_flatMap]
  apply list_sum_map_congr
  intro τ
  simpa [TaylorSeries.coefficientValue] using
    (BandExpansion.expandTerm_coefficients_stable C sign j.isLt τ M
      (BandExpansion.childCutoff c) c hc (BandExpansion.lt_childCutoff c) v)

/-- A finite band expansion has the actual child coefficients below its
cutoff, for arbitrary values of the outer terms and any real cutoff.
Source: 04-calculus.tex:245–277,292–303,315–346. -/
theorem prefixExpansion_value_eq_children (C : PacketCore Tag F n b)
    (γ : Space m) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (v : TermValuation m (j.val + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (prefixExpansion C γ sign j α M) =
      ∑ c ∈ (taylorChildren_left_finite C γ sign j α M).toFinset.filter
          (fun c => c < M),
        TaylorSeries.weight Z c *
          ((childTermsAt C γ sign j α c).map fun τ => TaylorTerm.value v τ).sum := by
  let x := prefixExpansion C γ sign j α M
  let E : Finset ℝ := (x.map Prod.fst).toFinset
  let childFinite := taylorChildren_left_finite C γ sign j α M
  let S : Finset ℝ := childFinite.toFinset.filter fun c => c < M
  let f : ℝ → ℂ := fun c => TaylorSeries.weight Z c * TaylorSeries.coefficientValue v c x
  let g : ℝ → ℂ := fun c => TaylorSeries.weight Z c *
    ((childTermsAt C γ sign j α c).map fun τ => TaylorTerm.value v τ).sum
  have hvalue : TaylorSeries.value v Z x = ∑ c ∈ E, f c := by
    simpa [E, f, x, TaylorSeries.coefficientValue] using
      (TaylorSeries.value_eq_coeffAt_sum v Z x)
  have hcoeff : ∀ c, c < M → TaylorSeries.coefficientValue v c x =
      ((childTermsAt C γ sign j α c).map fun τ => TaylorTerm.value v τ).sum := by
    intro c hc
    simpa [x] using
      prefixExpansion_coefficientValue_eq_childTermsAt C γ sign j α M v c hc
  have hE_lt : ∀ c ∈ E, c < M := by
    intro c hc
    have hc' : c ∈ (prefixExpansion C γ sign j α M).map Prod.fst := by
      exact List.mem_toFinset.mp (by simpa [E, x] using hc)
    rcases List.mem_map.mp hc' with ⟨p, hp, rfl⟩
    rcases List.mem_flatMap.mp (by simpa [prefixExpansion] using hp) with
      ⟨τ, hτ, hp⟩
    rcases List.mem_filter.mp hp with ⟨_, hlt⟩
    exact of_decide_eq_true hlt
  have hS_lt : ∀ c ∈ S, c < M := by
    intro c hc
    have hc' : c ∈ childFinite.toFinset.filter (fun c => c < M) := by
      simpa [S] using hc
    exact (Finset.mem_filter.mp hc').2
  have hfzero : ∀ c, c ∉ E → f c = 0 := by
    intro c hc
    simp only [f]
    rw [coefficientValue_eq_zero_of_not_mem_support v c x (by simpa [E] using hc)]
    simp
  have hgzero : ∀ c, c ∈ E → c ∉ S → g c = 0 := by
    intro c hcE hcS
    have hlt := hE_lt c hcE
    have hchild : c ∉ taylorChildren C γ sign j α := by
      intro hchild
      have hmem : c ∈ childFinite.toFinset :=
        (Set.Finite.mem_toFinset childFinite).mpr ⟨hchild, le_of_lt hlt⟩
      have hmemS : c ∈ S := by
        simp [S, hmem, hlt]
      exact hcS hmemS
    have hnil : childTermsAt C γ sign j α c = [] := by
      by_contra hn
      exact hchild hn
    simp [g, hnil]
  have hsumE : (∑ c ∈ E, f c) = ∑ c ∈ E ∪ S, f c := by
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro c hc hnot
    exact hfzero c hnot
  have hsumS : (∑ c ∈ S, g c) = ∑ c ∈ E ∪ S, g c := by
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro c hc hnot
    rcases Finset.mem_union.mp hc with hcE | hcS
    · exact hgzero c hcE hnot
    · exact False.elim (hnot hcS)
  have hsum : (∑ c ∈ E ∪ S, f c) = ∑ c ∈ E ∪ S, g c := by
    apply Finset.sum_congr rfl
    intro c hc
    change TaylorSeries.weight Z c * TaylorSeries.coefficientValue v c x =
      TaylorSeries.weight Z c *
        ((childTermsAt C γ sign j α c).map fun τ => TaylorTerm.value v τ).sum
    rw [hcoeff c (Finset.mem_union.mp hc |>.elim (hE_lt c) (hS_lt c))]
  calc
    TaylorSeries.value v Z (prefixExpansion C γ sign j α M) = ∑ c ∈ E, f c := by
      simpa [x] using hvalue
    _ = ∑ c ∈ E ∪ S, f c := hsumE
    _ = ∑ c ∈ E ∪ S, g c := hsum
    _ = ∑ c ∈ S, g c := hsumS.symm
    _ = _ := by simpa [S, g]

end Hilbert16.ExponentialMonomial
