import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.JetProduct
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorWordProduct
import Hilbert16.Retest.WordShuffle
/-!
# Finite regrouping of normalized Taylor products

The positional product sum can be regrouped by its two coefficient words.
Each pair occurs with its shuffle multiplicity, which cancels its real
factorial normalization. All sums use the actual finite coefficient fibers.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v

/-- Concatenating a positional partition retains exactly the source
letters and their multiplicities. -/
theorem append_perm_of_mem_derivativePartitions {α : Type u} (word : List α)
    {p : List α × List α} (hp : p ∈ derivativePartitions word) :
    (p.1 ++ p.2).Perm word := by
  induction word generalizing p with
  | nil =>
      have h : p = ([], []) := by simpa [derivativePartitions] using hp
      subst p
      exact List.Perm.refl _
  | cons a word ih =>
      simp only [derivativePartitions, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact (ih hq).cons a
      · exact List.perm_middle.trans ((ih hq).cons a)

private theorem sum_map_eq_count_mul {α : Type u} [DecidableEq α]
    {R : Type v} [Semiring R] (l : List α) (S : Finset α)
    (hS : ∀ a ∈ l, a ∈ S) (F : α → R) :
    (l.map F).sum = ∑ a ∈ S, (l.count a : R) * F a := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset
  · intro a ha
    exact hS a (List.mem_toFinset.mp ha)
  · intro a _ ha
    have hz : l.count a = 0 := List.count_eq_zero_of_not_mem (by simpa using ha)
    simp [hz]

private theorem sum_counts_eq_length {α : Type u} [DecidableEq α]
    (l : List α) (S : Finset α) (hS : ∀ a ∈ l, a ∈ S) :
    (∑ a ∈ S, l.count a) = l.length := by
  simpa [List.map_const'] using
    (sum_map_eq_count_mul l S hS (fun _ => (1 : ℕ))).symm

/-- Regrouping normalized positional partitions over a finite positive
coefficient fiber gives each ordered pair of coefficient words once. -/
theorem normalized_partition_regroup {Γ : Type u}
    [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
    {B : Set Γ} (hB : B.IsPWO) (hpos : ∀ b ∈ B, 0 < b) (g : Γ)
    {R : Type v} [CommRing R] (C : ℝ →+* R) (F : List Γ × List Γ → R) :
    (∑ word ∈ (finite_coefficientWords hB hpos g).toFinset,
      ((derivativePartitions word).map (fun p =>
        C (((p.1.length.factorial : ℝ) * (p.2.length.factorial : ℝ)) /
          (word.length.factorial : ℝ)) * F p)).sum) =
      ∑ p ∈ (finite_pairedCoefficientWords hB hpos g).toFinset, F p := by
  classical
  let W := (finite_coefficientWords hB hpos g).toFinset
  let P := (finite_pairedCoefficientWords hB hpos g).toFinset
  let weight (p : List Γ × List Γ) : R :=
    C (((p.1.length.factorial : ℝ) * (p.2.length.factorial : ℝ)) /
      ((p.1.length + p.2.length).factorial : ℝ)) * F p
  have hpartition (word : List Γ) (hw : word ∈ W) (p : List Γ × List Γ)
      (hp : p ∈ derivativePartitions word) : p ∈ P := by
    have hw' : word ∈ coefficientWords B g := by simpa [W] using hw
    have hperm := append_perm_of_mem_derivativePartitions word hp
    have hletters : ∀ b ∈ p.1 ++ p.2, b ∈ B :=
      fun b hb => hw'.1 b (hperm.mem_iff.mp hb)
    have hp' : p ∈ pairedCoefficientWords B g := by
      refine ⟨fun b hb => hletters b (List.mem_append_left _ hb),
        fun b hb => hletters b (List.mem_append_right _ hb), ?_⟩
      calc
        p.1.sum + p.2.sum = (p.1 ++ p.2).sum := List.sum_append.symm
        _ = word.sum := hperm.sum_eq
        _ = g := hw'.2
    simpa [P] using hp'
  have hshuffle (p : List Γ × List Γ) (hp : p ∈ P) (word : List Γ)
      (hw : word ∈ wordShuffles p.1 p.2) : word ∈ W := by
    have hp' : p ∈ pairedCoefficientWords B g := by simpa [P] using hp
    have hw' : word ∈ coefficientWords B g := by
      refine ⟨?_, (sum_mem_wordShuffles p.1 p.2 hw).trans hp'.2.2⟩
      intro b hb
      rcases letters_mem_wordShuffles p.1 p.2 hw b hb with hl | hr
      · exact hp'.1 b hl
      · exact hp'.2.1 b hr
    simpa [W] using hw'
  have hcount (p : List Γ × List Γ) (hp : p ∈ P) :
      (∑ word ∈ W, (derivativePartitions word).count p) =
        (p.1.length + p.2.length).choose p.1.length := by
    calc
      _ = ∑ word ∈ W, (wordShuffles p.1 p.2).count word := by
        apply Finset.sum_congr rfl
        intro word _
        simpa only [List.count, Bool.beq_eq_decide_eq] using
          (wordShuffles_multiplicity p.1 p.2 word).symm
      _ = (wordShuffles p.1 p.2).length := by
        simpa only [List.count, Bool.beq_eq_decide_eq] using
          sum_counts_eq_length _ W (hshuffle p hp)
      _ = _ := length_wordShuffles p.1 p.2
  change (∑ word ∈ W, _) = ∑ p ∈ P, F p
  calc
    _ = ∑ word ∈ W, ((derivativePartitions word).map weight).sum := by
      apply Finset.sum_congr rfl
      intro word _
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      have hlen : p.1.length + p.2.length = word.length := by
        simpa only [List.length_append] using
          (append_perm_of_mem_derivativePartitions word hp).length_eq
      simp only [weight, hlen]
    _ = ∑ word ∈ W, ∑ p ∈ P, ((derivativePartitions word).count p : R) * weight p := by
      apply Finset.sum_congr rfl
      intro word hw
      simpa only [List.count, Bool.beq_eq_decide_eq] using
        sum_map_eq_count_mul _ P (hpartition word hw) weight
    _ = ∑ p ∈ P, (∑ word ∈ W, ((derivativePartitions word).count p : R)) * weight p := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = ∑ p ∈ P,
        C (((p.1.length + p.2.length).choose p.1.length : ℕ) : ℝ) * weight p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [map_natCast, ← Nat.cast_sum, hcount p hp]
    _ = ∑ p ∈ P, F p := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp only [weight]
      rw [← mul_assoc, ← map_mul, shuffle_factorial_ratio, map_one, one_mul]

namespace OrdinaryChartMap

variable {Context : Type v} {c d : OrdinaryChart Context} {n : ℕ}

/-- At each increment exponent, the actual Taylor product is the finite
sum of the two input Taylor words with that combined exponent. -/
theorem sum_taylorJet_mul (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (g : FlagExponent n) (f h : ChartGerm d) :
    (∑ word ∈ (finite_coefficientWords Δ.prefixLeftFinite.isPWO Δ.support_positive g).toFinset,
      φ.taylorJet Δ word (f * h)) =
      ∑ p ∈ (finite_pairedCoefficientWords Δ.prefixLeftFinite.isPWO Δ.support_positive g).toFinset,
        φ.taylorJet Δ p.1 f * φ.taylorJet Δ p.2 h := by
  simp_rw [taylorJet_mul]
  exact normalized_partition_regroup Δ.prefixLeftFinite.isPWO Δ.support_positive g
    (ChartGerm.constantHom c) (fun p => φ.taylorJet Δ p.1 f * φ.taylorJet Δ p.2 h)

end OrdinaryChartMap

#print axioms append_perm_of_mem_derivativePartitions
#print axioms normalized_partition_regroup
#print axioms OrdinaryChartMap.sum_taylorJet_mul

end Hilbert16.Retest
