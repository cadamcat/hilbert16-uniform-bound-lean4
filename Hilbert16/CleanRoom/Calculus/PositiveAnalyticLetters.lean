import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawOwningWords
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.FormalTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticExponents
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSeries
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # Letter sets of a non-owning transition

The parent letters of a prefix are the letters of its completed words together with the nonzero
prefixes of the letters of the completed words of its retained children. The next letters are
the letters of those child words, the members' retained children over every parent letter, and
the members' positive retained children over the zero prefix. All of them are positive and
reachable in their own completed trees; their colored sums over the prefix are children of the
output, so the ones outside the retained exponents lie beyond the cutoff.
Source: `04-calculus.tex:243–306,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Finset Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- The letters of the completed words at a prefix with a given color. -/
def wordLetters (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (i : Fin s) : Finset (Retest.FlagExponent d.val) := by
  classical
  exact Finset.univ.biUnion fun p : CompletedPrefixTaylorIndex A sign d μ =>
    (Finset.univ.filter fun q : Fin p.1.val.length => p.2.val q = i).image fun q => p.1.val.get q

theorem get_mem_wordLetters {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length) :
    p.1.val.get q ∈ wordLetters A sign d μ (p.2.val q) := by
  classical
  unfold wordLetters
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩

theorem wordLetters_spec {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val} {i : Fin s}
    {ν : Retest.FlagExponent d.val} (h : ν ∈ wordLetters A sign d μ i) :
    ν ∈ completedPositivePrefixSupport A sign d ∧
      reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign (Nat.le_of_lt_succ d.isLt)
        (exponentCoordinates d.val ν) := by
  classical
  unfold wordLetters at h
  obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp h
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  have hqi : p.2.val q = i := (Finset.mem_filter.mp hq).2
  refine ⟨((mem_completedPrefixCoefficientWords A sign d μ p.1.val).mp p.1.property).1 _
    (List.get_mem _ _), ?_⟩
  rw [← hqi]
  exact completedPrefixTaylorIndex_reachable A sign d μ p q

/-- The letters of the completed words of the retained children of a prefix. -/
def childLetters (A : PacketTuple C s) (sign : Bool) (j : Fin m) (μ : Space j.val)
    (S : Finset ℝ) (i : Fin s) : Finset (Retest.FlagExponent (j.val + 1)) := by
  classical
  exact S.biUnion fun c => wordLetters A sign ⟨j.val + 1, by omega⟩ (Fin.snoc μ c) i

/-- The parent letters of a prefix. -/
def parentLetters (A : PacketTuple C s) (sign : Bool) (j : Fin m) (μ : Space j.val)
    (S : Finset ℝ) (i : Fin s) : Finset (Retest.FlagExponent j.val) := by
  classical
  exact wordLetters A sign j.castSucc μ i ∪
    ((childLetters A sign j μ S i).image (prefixProjection j.val)).filter (· ≠ 0)

/-- The next letters of a prefix. -/
def nextLetters (A : PacketTuple C s) (sign : Bool) (j : Fin m) (μ : Space j.val)
    (S : Finset ℝ) (termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ)
    (terms0 : Fin s → Finset ℝ) (i : Fin s) : Finset (Retest.FlagExponent (j.val + 1)) := by
  classical
  exact childLetters A sign j μ S i ∪
    ((parentLetters A sign j μ S i).biUnion fun ν =>
      (termsν i ν).image (childExponent j.val (exponentCoordinates j.val ν))) ∪
    ((terms0 i).filter (0 < ·)).image (childExponent j.val 0)

theorem mem_childLetters {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ} {c : ℝ}
    (hc : c ∈ S) (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc μ c))
    (q : Fin p.1.val.length) : p.1.val.get q ∈ childLetters A sign j μ S (p.2.val q) := by
  classical
  unfold childLetters
  exact Finset.mem_biUnion.mpr ⟨c, hc, get_mem_wordLetters p q⟩

theorem childLetters_spec {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ} {i : Fin s}
    {l : Retest.FlagExponent (j.val + 1)} (h : l ∈ childLetters A sign j μ S i) :
    l ∈ completedPositivePrefixSupport A sign ⟨j.val + 1, by omega⟩ ∧
      reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign
        (Nat.le_of_lt_succ (⟨j.val + 1, by omega⟩ : Fin (m + 1)).isLt)
        (exponentCoordinates (j.val + 1) l) := by
  classical
  unfold childLetters at h
  obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp h
  exact wordLetters_spec hc

/-- Every parent letter is a positive letter reachable in its own completed tree. -/
theorem parentLetters_spec {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ} {i : Fin s}
    {ν : Retest.FlagExponent j.val} (h : ν ∈ parentLetters A sign j μ S i) :
    ν ∈ completedPositivePrefixSupport A sign j.castSucc ∧
      reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign
        (Nat.le_of_lt_succ j.castSucc.isLt) (exponentCoordinates j.castSucc.val ν) := by
  classical
  unfold parentLetters at h
  rcases Finset.mem_union.mp h with h | h
  · exact wordLetters_spec h
  · obtain ⟨hν, hne⟩ := Finset.mem_filter.mp h
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hν
    obtain ⟨⟨hpos, -⟩, hreach⟩ := childLetters_spec hl
    have hcoord : exponentCoordinates j.val (prefixProjection j.val l) =
        Fin.init (exponentCoordinates (j.val + 1) l) := by
      show exponentCoordinates j.val (exponentOfCoordinates j.val _) = _
      exact exponentCoordinates_ofCoordinates _ _
    have hreach' : reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign
        (Nat.le_of_lt_succ j.castSucc.isLt) (exponentCoordinates j.castSucc.val
          (prefixProjection j.val l)) := by
      change reachableRawPrefix _ sign _ (exponentCoordinates j.val (prefixProjection j.val l))
      rw [hcoord]
      exact reachableRawPrefix_init _ sign hreach
    exact ⟨⟨prefixProjection_pos hpos hne, i, hreach'⟩, hreach'⟩

theorem mem_parentLetters_of_word {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ}
    (p : CompletedPrefixTaylorIndex A sign j.castSucc μ) (q : Fin p.1.val.length) :
    p.1.val.get q ∈ parentLetters A sign j μ S (p.2.val q) := by
  classical
  unfold parentLetters
  exact Finset.mem_union_left _ (get_mem_wordLetters p q)

theorem mem_nextLetters_of_child {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ}
    {termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ} {terms0 : Fin s → Finset ℝ}
    {i : Fin s} {l : Retest.FlagExponent (j.val + 1)} (h : l ∈ childLetters A sign j μ S i) :
    l ∈ nextLetters A sign j μ S termsν terms0 i := by
  classical
  unfold nextLetters
  exact Finset.mem_union_left _ (Finset.mem_union_left _ h)

theorem mem_nextLetters_of_terms {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ}
    {termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ} {terms0 : Fin s → Finset ℝ}
    {i : Fin s} {ν : Retest.FlagExponent j.val} (hν : ν ∈ parentLetters A sign j μ S i) {c : ℝ}
    (hc : c ∈ termsν i ν) :
    childExponent j.val (exponentCoordinates j.val ν) c ∈ nextLetters A sign j μ S termsν terms0 i := by
  classical
  unfold nextLetters
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨ν, hν, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩))

theorem mem_nextLetters_of_zero {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ}
    {termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ} {terms0 : Fin s → Finset ℝ}
    {i : Fin s} {c : ℝ} (hc : c ∈ terms0 i) (hpos : 0 < c) :
    childExponent j.val 0 c ∈ nextLetters A sign j μ S termsν terms0 i := by
  classical
  unfold nextLetters
  exact Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hpos⟩, rfl⟩)

/-- Every next letter is a positive letter reachable in its own completed tree. -/
theorem nextLetters_spec {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ}
    {termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ} {terms0 : Fin s → Finset ℝ}
    (htermsν : ∀ i ν c, c ∈ termsν i ν →
      c ∈ (A.core i).tree.children sign j (exponentCoordinates j.val ν))
    (hterms0 : ∀ i c, c ∈ terms0 i → c ∈ (A.core i).tree.children sign j 0)
    {i : Fin s} {l : Retest.FlagExponent (j.val + 1)}
    (h : l ∈ nextLetters A sign j μ S termsν terms0 i) :
    l ∈ completedPositivePrefixSupport A sign ⟨j.val + 1, by omega⟩ ∧
      reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign
        (Nat.le_of_lt_succ (⟨j.val + 1, by omega⟩ : Fin (m + 1)).isLt)
        (exponentCoordinates (j.val + 1) l) := by
  classical
  unfold nextLetters at h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact childLetters_spec h
    · obtain ⟨ν, hν, hl⟩ := Finset.mem_biUnion.mp h
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨⟨hνpos, -⟩, hνreach⟩ := parentLetters_spec hν
      have hreach : reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign
          (Nat.le_of_lt_succ (⟨j.val + 1, by omega⟩ : Fin (m + 1)).isLt)
          (exponentCoordinates (j.val + 1)
            (childExponent j.val (exponentCoordinates j.val ν) c)) := by
        rw [childExponent_coordinates]
        exact (AnalyticOperations.reachableRawPrefix_snoc_iff (zeroCompletedTree (A.core i).tree) sign j _ c).mpr
          ⟨hνreach, Or.inl (htermsν i ν c hc)⟩
      refine ⟨⟨?_, i, hreach⟩, hreach⟩
      rw [childExponent_pos_iff, exponentOfCoordinates_coordinates]
      exact Or.inl hνpos
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hcT, hpos⟩ := Finset.mem_filter.mp hc
    have hreach : reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign
        (Nat.le_of_lt_succ (⟨j.val + 1, by omega⟩ : Fin (m + 1)).isLt)
        (exponentCoordinates (j.val + 1) (childExponent j.val 0 c)) := by
      rw [childExponent_coordinates]
      exact (AnalyticOperations.reachableRawPrefix_snoc_iff (zeroCompletedTree (A.core i).tree) sign j _ c).mpr
        ⟨zeroCompletedTree_zero_reachable _ sign _, Or.inl (hterms0 i c hcT)⟩
    refine ⟨⟨?_, i, hreach⟩, hreach⟩
    rw [childExponent_pos_iff]
    exact Or.inr ⟨rfl, hpos⟩

/-- A next letter with a nonzero prefix has its prefix among the parent letters. -/
theorem nextLetters_prefix {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ}
    {termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ} {terms0 : Fin s → Finset ℝ}
    {i : Fin s} {l : Retest.FlagExponent (j.val + 1)}
    (h : l ∈ nextLetters A sign j μ S termsν terms0 i) (hne : prefixProjection j.val l ≠ 0) :
    prefixProjection j.val l ∈ parentLetters A sign j μ S i := by
  classical
  unfold nextLetters at h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · unfold parentLetters
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, h, rfl⟩, hne⟩)
    · obtain ⟨ν, hν, hl⟩ := Finset.mem_biUnion.mp h
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hl
      rw [prefixProjection_childExponent, exponentOfCoordinates_coordinates]
      exact hν
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exfalso
    apply hne
    rw [prefixProjection_childExponent]
    exact exponentOfCoordinates_zero _

/-- The members' retained terms over a parent letter are fiber terms of the next letters. -/
theorem terms_subset_fiberTerms {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ}
    {termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ} {terms0 : Fin s → Finset ℝ}
    {i : Fin s} {ν : Retest.FlagExponent j.val} (hν : ν ∈ parentLetters A sign j μ S i) :
    termsν i ν ⊆ fiberTerms (nextLetters A sign j μ S termsν terms0 i) ν := by
  classical
  intro c hc
  unfold fiberTerms
  refine Finset.mem_image.mpr ⟨childExponent j.val (exponentCoordinates j.val ν) c,
    Finset.mem_filter.mpr ⟨mem_nextLetters_of_terms hν hc, ?_⟩, lastExponent_childExponent _ _ _⟩
  rw [prefixProjection_childExponent, exponentOfCoordinates_coordinates]

theorem terms0_subset_fiberTerms {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ}
    {termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ} {terms0 : Fin s → Finset ℝ}
    (i : Fin s) :
    (terms0 i).filter (0 < ·) ⊆ fiberTerms (nextLetters A sign j μ S termsν terms0 i) 0 := by
  classical
  intro c hc
  obtain ⟨hcT, hpos⟩ := Finset.mem_filter.mp hc
  unfold fiberTerms
  refine Finset.mem_image.mpr ⟨childExponent j.val 0 c,
    Finset.mem_filter.mpr ⟨mem_nextLetters_of_zero hcT hpos, ?_⟩, lastExponent_childExponent _ _ _⟩
  rw [prefixProjection_childExponent]
  exact exponentOfCoordinates_zero _

/-- A fiber term of a next letter is a child of its prefix in the completed tree. -/
theorem fiberTerms_child {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ}
    {termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ} {terms0 : Fin s → Finset ℝ}
    (htermsν : ∀ i ν c, c ∈ termsν i ν →
      c ∈ (A.core i).tree.children sign j (exponentCoordinates j.val ν))
    (hterms0 : ∀ i c, c ∈ terms0 i → c ∈ (A.core i).tree.children sign j 0)
    {i : Fin s} {ν : Retest.FlagExponent j.val} {c : ℝ}
    (hc : c ∈ fiberTerms (nextLetters A sign j μ S termsν terms0 i) ν) :
    c ∈ (A.core i).tree.children sign j (exponentCoordinates j.val ν) ∨ c = 0 := by
  classical
  unfold fiberTerms at hc
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hlL, hlν⟩ := Finset.mem_filter.mp hl
  have hreach := (nextLetters_spec htermsν hterms0 hlL).2
  rw [eq_childExponent j.val l, childExponent_coordinates, hlν] at hreach
  exact ((AnalyticOperations.reachableRawPrefix_snoc_iff (zeroCompletedTree (A.core i).tree) sign j _ _).mp hreach).2

/-- The colored sums of next letters over the prefix outside the retained exponents of the
output lie beyond its cutoff. -/
theorem high_of_letterSums (H : RegularOperation A B) (rm : Room A H.domain)
    {sign : Bool} {j : Fin m} {μ : Space j.val} (M : ℝ)
    {termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ} {terms0 : Fin s → Finset ℝ}
    (htermsν : ∀ i ν c, c ∈ termsν i ν →
      c ∈ (A.core i).tree.children sign j (exponentCoordinates j.val ν))
    (hterms0 : ∀ i c, c ∈ terms0 i → c ∈ (A.core i).tree.children sign j 0) (N : ℕ) :
    ∀ l ∈ (letterSums (nextLetters A sign j μ
        (sourcePrefixTruncation (core H rm).tree sign j μ M).terms termsν terms0) N).filter
        (fun l => prefixProjection j.val l = exponentOfCoordinates j.val μ),
      lastExponent j.val l ∉ (sourcePrefixTruncation (core H rm).tree sign j μ M).terms →
        M + 1 ≤ lastExponent j.val l := by
  classical
  intro l hl hlS
  obtain ⟨hlsum, hlμ⟩ := Finset.mem_filter.mp hl
  simp only [letterSums, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_range] at hlsum
  obtain ⟨p, -, col, ν, hν, hsum⟩ := hlsum
  have hclosure : l ∈ AddSubmonoid.closure
      (completedPositivePrefixSupport A sign ⟨j.val + 1, by omega⟩) := by
    rw [← hsum]
    exact sum_mem fun q _ =>
      AddSubmonoid.subset_closure (nextLetters_spec htermsν hterms0
        (Fintype.mem_piFinset.mp hν q)).1
  have hlc : l = childExponent j.val μ (lastExponent j.val l) := by
    conv_lhs => rw [eq_childExponent j.val l]
    rw [hlμ, exponentCoordinates_ofCoordinates]
  have hchild : lastExponent j.val l ∈ (core H rm).tree.children sign j μ := by
    apply Or.inr
    show childExponent j.val μ (lastExponent j.val l) ∈
      AddSubmonoid.closure (completedPositivePrefixSupport A sign ⟨j.val + 1, by omega⟩)
    rw [← hlc]
    exact hclosure
  let St := sourcePrefixTruncation (core H rm).tree sign j μ M
  have hcut : St.cutoff = max 0 M + 1 := rfl
  have hnot : ¬ lastExponent j.val l < St.cutoff := fun hlt =>
    hlS ((St.exact_terms _).mpr ⟨hchild, hlt⟩)
  rw [hcut] at hnot
  have := le_max_right 0 M
  linarith [not_lt.mp hnot]

#print axioms parentLetters_spec
#print axioms nextLetters_spec
#print axioms high_of_letterSums

end Hilbert16.CleanRoom.PositiveAnalytic
