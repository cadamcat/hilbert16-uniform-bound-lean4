import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.Statements
/-!
# Pairwise comparability for simultaneous preparation

Two definable scalar functions over a definable base admit a finite
definable partition into pieces on each of which one of them dominates
the other. This is the pairwise form of the simultaneous-reduction
comparability clause: on each piece, one of the two ratios is bounded,
which is the input shape the domination-driven sum step consumes.
-/

namespace Hilbert16.Preparation

open Set

/-- Nonpositive sublevel sets of definable scalar functions are definable. -/
theorem GloballySubanalyticOn.sublevel_nonpos {n : ℕ} {B : Set (Space n)}
    {f : Space n → ℝ} (hf : GloballySubanalyticOn B f) :
    GloballySubanalytic {x | x ∈ B ∧ f x ≤ 0} := by
  have hH : GloballySubanalytic {z : Space (n + 1) | z (Fin.last n) ≤ 0} := by
    have hpos := GloballySubanalytic.polynomial_lt (MvPolynomial.C (0 : ℝ))
      (MvPolynomial.X (Fin.last n))
    have hcomp := hpos.compl
    convert hcomp using 1
    ext z
    simp only [Set.mem_ofPred_eq, mem_compl_iff, MvPolynomial.eval_C,
      MvPolynomial.eval_X, not_lt]
  have hG : GloballySubanalytic
      {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} := hf
  have hP := (hG.inter hH).projection
  convert hP using 1
  ext x
  constructor
  · rintro ⟨hxB, hle⟩
    refine ⟨f x, ⟨by simpa only [Fin.init_snoc] using hxB, ?_⟩, ?_⟩
    · simp only [Fin.snoc_last, Fin.init_snoc]
    · simpa only [Set.mem_ofPred_eq, Fin.snoc_last] using hle
  · rintro ⟨t, hmemG, hmemH⟩
    have hGB : x ∈ B := by simpa only [Fin.init_snoc] using hmemG.1
    have hEq : t = f x := by
      simpa only [Fin.snoc_last, Fin.init_snoc] using hmemG.2
    have hle : t ≤ 0 := by
      simpa only [Set.mem_ofPred_eq, Fin.snoc_last] using hmemH
    exact ⟨hGB, by rw [← hEq]; exact hle⟩

/-- The bounded-ratio locus of two definable functions is definable. -/
theorem exists_definable_pair_comparison_locus {n : ℕ} (C : Set (Space n))
    (f g : Space n → ℝ) (hC : GloballySubanalytic C)
    (hf : GloballySubanalyticOn C f) (hg : GloballySubanalyticOn C g) :
    GloballySubanalytic {x | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} := by
  have hf2 : GloballySubanalyticOn C (fun x => f x ^ 2) :=
    (hf.mul hf hC).congr (fun x _ => by rw [pow_two])
  have h2g : GloballySubanalyticOn C (fun x => 2 * g x) :=
    (GloballySubanalyticOn.const hC 2).mul hg hC
  have hg2 : GloballySubanalyticOn C (fun x => (2 * g x) ^ 2) :=
    (h2g.mul h2g hC).congr (fun x _ => by rw [pow_two])
  have hdiff : GloballySubanalyticOn C (fun x => f x ^ 2 - (2 * g x) ^ 2) := by
    have hneg : GloballySubanalyticOn C (fun x => -((2 * g x) ^ 2)) :=
      ((GloballySubanalyticOn.const hC (-1)).mul hg2 hC).congr
        (fun x _ => by simp only [neg_one_mul])
    exact (hf2.add hneg hC).congr (fun x _ => by rw [sub_eq_add_neg])
  have hsub := hdiff.sublevel_nonpos
  convert hsub using 1
  ext x
  simp only [Set.mem_ofPred_eq, sub_nonpos]

/-- Pairwise comparability: two definable functions dominate one another
on each piece of a finite definable partition. -/
theorem exists_pair_comparability_partition {n : ℕ} (C : Set (Space n))
    (f g : Space n → ℝ) (hC : GloballySubanalytic C)
    (hf : GloballySubanalyticOn C f) (hg : GloballySubanalyticOn C g) :
    ∃ E : Fin 4 → Set (Space n),
      (∀ i, GloballySubanalytic (E i)) ∧ (∀ i, E i ⊆ C) ∧
      (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
      (∀ z ∈ C, ∃ i, z ∈ E i) ∧
      ∀ i, (∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ z ∈ E i, |f z| ≤ K0 * |g z|) ∨
        (∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ z ∈ E i, |g z| ≤ K0 * |f z|) := by
  classical
  have hZf : GloballySubanalytic {x : Space n | x ∈ C ∧ f x = 0} :=
    hf.eq_const 0
  have hZg : GloballySubanalytic {x : Space n | x ∈ C ∧ g x = 0} :=
    hg.eq_const 0
  have hL : GloballySubanalytic
      {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} :=
    exists_definable_pair_comparison_locus C f g hC hf hg
  refine ⟨![{x : Space n | x ∈ C ∧ f x = 0},
      {x : Space n | x ∈ C ∧ g x = 0} \ {x : Space n | x ∈ C ∧ f x = 0},
      {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} \
        ({x : Space n | x ∈ C ∧ f x = 0} ∪ {x : Space n | x ∈ C ∧ g x = 0}),
      C \ ({x : Space n | x ∈ C ∧ f x = 0} ∪
        {x : Space n | x ∈ C ∧ g x = 0} ∪
        {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2})],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · show GloballySubanalytic {x : Space n | x ∈ C ∧ f x = 0}
      exact hZf
    · show GloballySubanalytic
        ({x : Space n | x ∈ C ∧ g x = 0} \ {x : Space n | x ∈ C ∧ f x = 0})
      rw [Set.sdiff_eq]
      exact hZg.inter hZf.compl
    · show GloballySubanalytic
        ({x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} \
          ({x : Space n | x ∈ C ∧ f x = 0} ∪ {x : Space n | x ∈ C ∧ g x = 0}))
      rw [Set.sdiff_eq]
      exact hL.inter (hZf.union hZg).compl
    · show GloballySubanalytic
        (C \ ({x : Space n | x ∈ C ∧ f x = 0} ∪
          {x : Space n | x ∈ C ∧ g x = 0} ∪
          {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2}))
      rw [Set.sdiff_eq]
      exact hC.inter ((hZf.union hZg).union hL).compl
  · intro i
    fin_cases i
    · show {x : Space n | x ∈ C ∧ f x = 0} ⊆ C
      exact fun _ hz => hz.1
    · show {x : Space n | x ∈ C ∧ g x = 0} \
        {x : Space n | x ∈ C ∧ f x = 0} ⊆ C
      exact fun _ hz => (hz.1).1
    · show {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} \
        ({x : Space n | x ∈ C ∧ f x = 0} ∪
          {x : Space n | x ∈ C ∧ g x = 0}) ⊆ C
      exact fun _ hz => (hz.1).1
    · show C \ ({x : Space n | x ∈ C ∧ f x = 0} ∪
        {x : Space n | x ∈ C ∧ g x = 0} ∪
        {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2}) ⊆ C
      exact fun _ hz => hz.1
  · intro i j hij
    fin_cases i <;> fin_cases j
    · simp at hij
    · show Disjoint {x : Space n | x ∈ C ∧ f x = 0}
        ({x : Space n | x ∈ C ∧ g x = 0} \ {x : Space n | x ∈ C ∧ f x = 0})
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx'.2 hx
    · show Disjoint {x : Space n | x ∈ C ∧ f x = 0}
        ({x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} \
          ({x : Space n | x ∈ C ∧ f x = 0} ∪ {x : Space n | x ∈ C ∧ g x = 0}))
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx'.2 (Or.inl hx)
    · show Disjoint {x : Space n | x ∈ C ∧ f x = 0}
        (C \ ({x : Space n | x ∈ C ∧ f x = 0} ∪
          {x : Space n | x ∈ C ∧ g x = 0} ∪
          {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2}))
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx'.2 (Or.inl (Or.inl hx))
    · show Disjoint
        ({x : Space n | x ∈ C ∧ g x = 0} \ {x : Space n | x ∈ C ∧ f x = 0})
        {x : Space n | x ∈ C ∧ f x = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx.2 hx'
    · simp at hij
    · show Disjoint
        ({x : Space n | x ∈ C ∧ g x = 0} \ {x : Space n | x ∈ C ∧ f x = 0})
        ({x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} \
          ({x : Space n | x ∈ C ∧ f x = 0} ∪ {x : Space n | x ∈ C ∧ g x = 0}))
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx'.2 (Or.inr hx.1)
    · show Disjoint
        ({x : Space n | x ∈ C ∧ g x = 0} \ {x : Space n | x ∈ C ∧ f x = 0})
        (C \ ({x : Space n | x ∈ C ∧ f x = 0} ∪
          {x : Space n | x ∈ C ∧ g x = 0} ∪
          {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2}))
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx'.2 (Or.inl (Or.inr hx.1))
    · show Disjoint
        ({x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} \
          ({x : Space n | x ∈ C ∧ f x = 0} ∪ {x : Space n | x ∈ C ∧ g x = 0}))
        {x : Space n | x ∈ C ∧ f x = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx.2 (Or.inl hx')
    · show Disjoint
        ({x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} \
          ({x : Space n | x ∈ C ∧ f x = 0} ∪ {x : Space n | x ∈ C ∧ g x = 0}))
        ({x : Space n | x ∈ C ∧ g x = 0} \ {x : Space n | x ∈ C ∧ f x = 0})
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx.2 (Or.inr hx'.1)
    · simp at hij
    · show Disjoint
        ({x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} \
          ({x : Space n | x ∈ C ∧ f x = 0} ∪ {x : Space n | x ∈ C ∧ g x = 0}))
        (C \ ({x : Space n | x ∈ C ∧ f x = 0} ∪
          {x : Space n | x ∈ C ∧ g x = 0} ∪
          {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2}))
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx'.2 (Or.inr hx.1)
    · show Disjoint
        (C \ ({x : Space n | x ∈ C ∧ f x = 0} ∪
          {x : Space n | x ∈ C ∧ g x = 0} ∪
          {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2}))
        {x : Space n | x ∈ C ∧ f x = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx.2 (Or.inl (Or.inl hx'))
    · show Disjoint
        (C \ ({x : Space n | x ∈ C ∧ f x = 0} ∪
          {x : Space n | x ∈ C ∧ g x = 0} ∪
          {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2}))
        ({x : Space n | x ∈ C ∧ g x = 0} \ {x : Space n | x ∈ C ∧ f x = 0})
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx.2 (Or.inl (Or.inr hx'.1))
    · show Disjoint
        (C \ ({x : Space n | x ∈ C ∧ f x = 0} ∪
          {x : Space n | x ∈ C ∧ g x = 0} ∪
          {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2}))
        ({x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} \
          ({x : Space n | x ∈ C ∧ f x = 0} ∪ {x : Space n | x ∈ C ∧ g x = 0}))
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx.2 (Or.inr hx'.1)
    · simp at hij
  · intro z hzC
    by_cases h1 : f z = 0
    · exact ⟨0, hzC, h1⟩
    · by_cases h2 : g z = 0
      · exact ⟨1, ⟨hzC, h2⟩, fun hcon => h1 hcon.2⟩
      · by_cases h3 : f z ^ 2 ≤ (2 * g z) ^ 2
        · exact ⟨2, ⟨hzC, h3⟩,
            fun hcon => hcon.elim (fun h => h1 h.2) (fun h => h2 h.2)⟩
        · refine ⟨3, hzC, ?_⟩
          rintro ((⟨_, hfeq⟩ | ⟨_, hgeq⟩) | hL)
          · exact h1 hfeq
          · exact h2 hgeq
          · exact h3 hL.2
  · intro i
    fin_cases i
    · show (∃ K0 : ℝ, 0 ≤ K0 ∧
          ∀ z ∈ {x : Space n | x ∈ C ∧ f x = 0}, |f z| ≤ K0 * |g z|) ∨ _
      exact Or.inl ⟨0, le_refl 0, fun z hz => by
        rw [hz.2, abs_zero, zero_mul]⟩
    · show _ ∨ (∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ z ∈
        ({x : Space n | x ∈ C ∧ g x = 0} \
          {x : Space n | x ∈ C ∧ f x = 0}), |g z| ≤ K0 * |f z|)
      exact Or.inr ⟨0, le_refl 0, fun z hz => by
        rw [hz.1.2, abs_zero, zero_mul]⟩
    · show (∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ z ∈
          ({x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2} \
            ({x : Space n | x ∈ C ∧ f x = 0} ∪
              {x : Space n | x ∈ C ∧ g x = 0})), |f z| ≤ K0 * |g z|) ∨ _
      refine Or.inl ⟨2, zero_le_two, fun z hz => ?_⟩
      have hsq : f z ^ 2 ≤ |2 * g z| ^ 2 := by
        rw [sq_abs]
        exact hz.1.2
      have hle : |f z| ≤ |2 * g z| :=
        abs_le_of_sq_le_sq hsq (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg (zero_le_two (α := ℝ))] at hle
      linarith
    · show _ ∨ (∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ z ∈        (C \ ({x : Space n | x ∈ C ∧ f x = 0} ∪
          {x : Space n | x ∈ C ∧ g x = 0} ∪
          {x : Space n | x ∈ C ∧ f x ^ 2 ≤ (2 * g x) ^ 2})),
          |g z| ≤ K0 * |f z|)
      refine Or.inr ⟨1 / 2, by positivity, fun z hz => ?_⟩
      have hlt : (2 * g z) ^ 2 < |f z| ^ 2 := by
        rw [sq_abs]
        exact lt_of_not_ge (fun hcon => hz.2 (Or.inr ⟨hz.1, hcon⟩))
      have hle : |2 * g z| < |f z| :=
        abs_lt_of_sq_lt_sq hlt (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg (zero_le_two (α := ℝ))] at hle
      linarith
