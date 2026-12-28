import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawOwningWords
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedRemainder
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticExponents
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The fibers of the next letters at the raised budget

Take a transition of the output at a prefix `μ` with budget `M`, and its retained children `S` below `max 0 M + 1`. The
members are read at their canonical terms at the raised budget `memberBudget`. A letter of a completed word of a retained
child has its last exponent below the raised budget: the last exponents of the word sum to the child, the letters with a
zero prefix have positive last exponents, and the others form a completed word of `μ`, so there are at most
`maxWordLength` of them, each with a last exponent at least one minus the growth margin
(`PositiveAnalytic.childWordLetter_last_lt`). Hence the fiber of the next letters over a parent letter lies in the
canonical terms there and the zero child (`PositiveAnalytic.fiberTerms_subset_insert_zero`), and the fiber over the zero
prefix is the set of positive canonical terms there (`PositiveAnalytic.fiberTerms_zero`). So the remainder over the
fiber at a parent letter is the remainder of the member's transition at its canonical terms
(`PositiveAnalytic.fiber_remainder_eq`, `PositiveAnalytic.fiber_remainder_bound`).
Source: `04-calculus.tex:243–306,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}

/-- The members' canonical terms at a member prefix of a transition of the output, at the raised budget. -/
def memberTermsAt (A : PacketTuple C s) (sign : Bool) (j : Fin m) (μ : Space j.val) (M : ℝ) (i : Fin s)
    (ν : Retest.FlagExponent j.val) : Finset ℝ :=
  (sourcePrefixTruncation (A.core i).tree sign j (exponentCoordinates j.val ν)
    (memberBudget A ⟨sign, j, μ, M⟩)).terms

/-- The members' canonical terms at the zero prefix of the band of a transition of the output, at the raised budget. -/
def memberZeroTerms (A : PacketTuple C s) (sign : Bool) (j : Fin m) (μ : Space j.val) (M : ℝ) (i : Fin s) :
    Finset ℝ :=
  (sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, μ, M⟩)).terms

theorem memberTermsAt_children {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} (i : Fin s)
    (ν : Retest.FlagExponent j.val) {c : ℝ} (hc : c ∈ memberTermsAt A sign j μ M i ν) :
    c ∈ (A.core i).tree.children sign j (exponentCoordinates j.val ν) :=
  (((sourcePrefixTruncation (A.core i).tree sign j _ _).exact_terms c).mp hc).1

theorem memberZeroTerms_children {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} (i : Fin s) {c : ℝ}
    (hc : c ∈ memberZeroTerms A sign j μ M i) : c ∈ (A.core i).tree.children sign j 0 :=
  (((sourcePrefixTruncation (A.core i).tree sign j _ _).exact_terms c).mp hc).1

/-- The raised budget is at least one. -/
theorem one_le_memberBudget (t : TransitionRequest m) : 1 ≤ memberBudget A t := by
  have h1 := one_le_parentGrowthMargin (A := A) t
  have h2 : (0 : ℝ) ≤ (maxWordLength A t.sign t.band.castSucc t.prefixValues : ℝ) := Nat.cast_nonneg _
  have h3 := le_max_left (0 : ℝ) t.budget
  have h4 := mul_nonneg h2 (zero_le_one.trans h1)
  unfold memberBudget
  linarith

/-- A child of the tree below the raised budget is a canonical term there. -/
theorem mem_memberTermsAt {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {i : Fin s}
    {ν : Retest.FlagExponent j.val} {c : ℝ}
    (hc : c ∈ (A.core i).tree.children sign j (exponentCoordinates j.val ν))
    (hlt : c < memberBudget A ⟨sign, j, μ, M⟩) : c ∈ memberTermsAt A sign j μ M i ν := by
  refine ((sourcePrefixTruncation (A.core i).tree sign j _ _).exact_terms c).mpr ⟨hc, ?_⟩
  show c < max 0 (memberBudget A ⟨sign, j, μ, M⟩) + 1
  exact hlt.trans_le ((le_max_right 0 _).trans (le_add_of_nonneg_right zero_le_one))

private theorem sum_filter_of_zero' {α : Type} [AddMonoid α] (L : List α) (p : α → Bool)
    (hp : ∀ a, p a = false → a = 0) : (L.filter p).sum = L.sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : p a
    · have ha := hp a h
      rw [List.filter_cons, h]
      simp [ih, ha]
    · rw [List.filter_cons, h]
      simp [ih]

private theorem sum_negPart_le {j : ℕ} (L : List (Retest.FlagExponent (j + 1)))
    (pr : Retest.FlagExponent j → Bool) (hpr : ∀ x, pr x = false → x = 0) {a : ℝ}
    (h0 : ∀ l ∈ L, prefixProjection j l = 0 → max 0 (-lastExponent j l) = 0)
    (h1 : ∀ l ∈ L, max 0 (-lastExponent j l) ≤ a) :
    (L.map fun l => max 0 (-lastExponent j l)).sum ≤ a * ((L.map (prefixProjection j)).filter pr).length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have ih' := ih (fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => h1 l' (List.mem_cons_of_mem _ hl'))
    simp only [List.map_cons, List.sum_cons]
    cases hp : pr (prefixProjection j l)
    · rw [List.filter_cons, hp, if_neg Bool.false_ne_true, h0 l List.mem_cons_self (hpr _ hp)]
      linarith
    · rw [List.filter_cons, hp, if_pos rfl, List.length_cons, Nat.cast_succ, mul_add, mul_one]
      have := h1 l List.mem_cons_self
      linarith

/-- A letter of a completed word of a child of a prefix with a nonzero prefix projects to a parent letter. -/
theorem childWordLetter_parent {sign : Bool} {j : Fin m} {μ : Space j.val} {c' : ℝ}
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc μ c')) (r : Fin p.1.val.length)
    (hne : prefixProjection j.val (p.1.val.get r) ≠ 0) :
    prefixProjection j.val (p.1.val.get r) ∈ parentLetters A sign j μ {c'} (p.2.val r) := by
  classical
  have hchild := mem_childLetters (Finset.mem_singleton_self c') p r
  unfold parentLetters
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hchild, rfl⟩, hne⟩)

/-- The nonzero prefixes of the letters of a completed word of a child of a prefix are at most as many as the letters of
the longest completed word of the prefix. -/
theorem childWord_projected_length_le {sign : Bool} {j : Fin m} {μ : Space j.val} {c' : ℝ}
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc μ c'))
    (pr : Retest.FlagExponent j.val → Bool) (hpr : ∀ x, pr x = true ↔ x ≠ 0) :
    ((p.1.val.map (prefixProjection j.val)).filter pr).length ≤ maxWordLength A sign j.castSucc μ := by
  classical
  obtain ⟨-, hsum⟩ := (mem_completedPrefixCoefficientWords A sign _ _ p.1.val).mp p.1.property
  have hzero : ∀ a, pr a = false → a = 0 := fun a ha => by
    by_contra h
    have := (hpr a).mpr h
    rw [ha] at this
    exact Bool.false_ne_true this
  have hW : (p.1.val.map (prefixProjection j.val)).filter pr ∈ completedPrefixCoefficientWords A sign j.castSucc μ := by
    rw [mem_completedPrefixCoefficientWords]
    refine ⟨fun ν' hν' => ?_, ?_⟩
    · obtain ⟨hν'm, hdec⟩ := List.mem_filter.mp hν'
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hν'm
      obtain ⟨r', rfl⟩ := List.mem_iff_get.mp hl'
      exact (parentLetters_spec (childWordLetter_parent p r' ((hpr _).mp hdec))).1
    · rw [sum_filter_of_zero' _ pr hzero, ← map_list_sum (prefixProjection j.val), hsum]
      exact prefixProjection_childExponent j.val μ c'
  have hsupp := ((mem_completedPrefixCoefficientWords A sign j.castSucc μ _).mp hW).1
  exact length_le_maxWordLength (A := A) ⟨⟨_, hW⟩, ⟨fun r => Classical.choose (hsupp _ (List.get_mem _ r)).2,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => Classical.choose_spec (hsupp _ (List.get_mem _ r)).2⟩⟩⟩

/-- A letter of a completed word of a child of a prefix loses at most the growth margin less one in its last
exponent. -/
theorem childWordLetter_negPart_le {sign : Bool} {j : Fin m} {μ : Space j.val} {M c' : ℝ}
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc μ c'))
    {l : Retest.FlagExponent (j.val + 1)} (hl : l ∈ p.1.val) :
    max 0 (-lastExponent j.val l) ≤ parentGrowthMargin A ⟨sign, j, μ, M⟩ - 1 := by
  have hγ : 1 ≤ parentGrowthMargin A ⟨sign, j, μ, M⟩ := one_le_parentGrowthMargin _
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hl
  by_cases hz : prefixProjection j.val (p.1.val.get r) = 0
  · obtain ⟨hletters, -⟩ := (mem_completedPrefixCoefficientWords A sign _ _ p.1.val).mp p.1.property
    have hpos := lastExponent_pos (hletters _ hl).1 hz
    rw [max_eq_left (by linarith)]
    linarith
  · have hsrc := parentLetters_mem_sourcePrefixes (childWordLetter_parent p r hz)
    have hreach : reachableRawPrefix (zeroCompletedTree (A.core (p.2.val r)).tree) sign
        (Nat.le_of_lt_succ (⟨j.val + 1, by omega⟩ : Fin (m + 1)).isLt)
        (exponentCoordinates (j.val + 1) (p.1.val.get r)) :=
      completedPrefixTaylorIndex_reachable A sign ⟨j.val + 1, by omega⟩ (Fin.snoc μ c') p r
    rw [eq_childExponent j.val (p.1.val.get r), childExponent_coordinates] at hreach
    have hsplit : lastExponent j.val (p.1.val.get r) ∈ (A.core (p.2.val r)).tree.children sign j
          (exponentCoordinates j.val (prefixProjection j.val (p.1.val.get r))) ∨
        lastExponent j.val (p.1.val.get r) = 0 :=
      ((AnalyticOperations.reachableRawPrefix_snoc_iff
        (zeroCompletedTree (A.core (p.2.val r)).tree) sign j _ _).mp hreach).2
    rcases hsplit with hc | hc
    · have := one_sub_child_le_parentGrowthMargin ⟨sign, j, μ, M⟩ (p.2.val r) hsrc hc
      exact max_le (by linarith) (by linarith)
    · rw [hc, neg_zero, max_self]
      linarith

private theorem last_bound {x c' sn γ w K M : ℝ} (hsingle : max 0 x ≤ c' + sn) (hneg : sn ≤ (γ - 1) * w)
    (hw : w ≤ K) (hγ : 1 ≤ γ) (hK : 0 ≤ K) (hc' : c' < max 0 M + 1) : x < max 0 M + K * γ + 1 := by
  have h1 : (γ - 1) * w ≤ (γ - 1) * K := mul_le_mul_of_nonneg_left hw (by linarith)
  have h2 : (γ - 1) * K = K * γ - K := by ring
  have h3 := le_max_right 0 x
  linarith

/-- **The last exponents of the letters of a retained child's words.** Every letter of a completed word of a child
`c' < max 0 M + 1` of a prefix `μ` has its last exponent below the raised budget of the transition `⟨sign, j, μ, M⟩`:
the last exponents of the word sum to `c'`, the letters with a zero prefix have positive last exponents, and the others,
at most `maxWordLength` of them, lose at most the growth margin less one each. -/
theorem childWordLetter_last_lt {sign : Bool} {j : Fin m} {μ : Space j.val} {M c' : ℝ} (hc' : c' < max 0 M + 1)
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc μ c')) (q : Fin p.1.val.length) :
    lastExponent j.val (p.1.val.get q) < memberBudget A ⟨sign, j, μ, M⟩ := by
  classical
  have hγ : 1 ≤ parentGrowthMargin A ⟨sign, j, μ, M⟩ := one_le_parentGrowthMargin _
  obtain ⟨hletters, hsum⟩ := (mem_completedPrefixCoefficientWords A sign _ _ p.1.val).mp p.1.property
  have hlast : (p.1.val.map (lastExponent j.val)).sum = c' := by
    rw [← map_list_sum (lastExponent j.val), hsum]
    exact lastExponent_childExponent j.val μ c'
  have h0 : ∀ l ∈ p.1.val, prefixProjection j.val l = 0 → max 0 (-lastExponent j.val l) = 0 := by
    intro l hl hz
    exact max_eq_left (neg_nonpos.mpr (lastExponent_pos (hletters l hl).1 hz).le)
  have hneg := sum_negPart_le p.1.val (fun x => decide (x ≠ 0)) (fun x hx => by simpa using hx)
    h0 (fun l hl => childWordLetter_negPart_le (M := M) p hl)
  have hlen := childWord_projected_length_le p (fun x => decide (x ≠ 0)) (fun x => by simp)
  have key : ∀ x : ℝ, max 0 x = x + max 0 (-x) := fun x => by
    rcases le_total 0 x with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
      ring
  have hpos : (p.1.val.map fun l => max 0 (lastExponent j.val l)).sum =
      (p.1.val.map (lastExponent j.val)).sum + (p.1.val.map fun l => max 0 (-lastExponent j.val l)).sum := by
    rw [← List.sum_map_add]
    congr 1
    exact List.map_congr_left fun l _ => key (lastExponent j.val l)
  have hsingle : max 0 (lastExponent j.val (p.1.val.get q)) ≤
      (p.1.val.map fun l => max 0 (lastExponent j.val l)).sum :=
    List.single_le_sum (fun x hx => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
        exact le_max_left _ _) _
      (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
  rw [hpos, hlast] at hsingle
  show _ < max 0 M + (maxWordLength A sign j.castSucc μ : ℝ) * parentGrowthMargin A ⟨sign, j, μ, M⟩ + 2
  have hb := last_bound hsingle hneg (Nat.cast_le.mpr hlen) hγ (Nat.cast_nonneg _) hc'
  linarith

section Fibers

variable {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {S : Finset ℝ}

/-- **The fiber over a parent letter.** With the retained children of the output below `max 0 M + 1` and the members
read at their canonical terms at the raised budget, the fiber of the next letters over a parent letter lies in the
canonical terms there and the zero child. -/
theorem fiberTerms_subset_insert_zero (hS : ∀ c ∈ S, c < max 0 M + 1) {i : Fin s} {ν : Retest.FlagExponent j.val}
    (hν : ν ∈ parentLetters A sign j μ S i) :
    fiberTerms (nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i) ν ⊆
      insert 0 (memberTermsAt A sign j μ M i ν) := by
  classical
  intro c hc
  have hchild := fiberTerms_child (fun i ν c hc => memberTermsAt_children i ν hc)
    (fun i c hc => memberZeroTerms_children i hc) hc
  have hνpos := (parentLetters_spec hν).1.1
  unfold fiberTerms at hc
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hlL, hlν⟩ := Finset.mem_filter.mp hl
  unfold nextLetters at hlL
  rcases Finset.mem_union.mp hlL with h | h
  · rcases Finset.mem_union.mp h with h | h
    · unfold childLetters at h
      obtain ⟨c', hc'S, hword⟩ := Finset.mem_biUnion.mp h
      unfold wordLetters at hword
      obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hword
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
      have hlt := childWordLetter_last_lt (A := A) (hS c' hc'S) p q
      rcases hchild with h' | h'
      · exact Finset.mem_insert_of_mem (mem_memberTermsAt h' hlt)
      · rw [h']
        exact Finset.mem_insert_self _ _
    · obtain ⟨ν', hν', hl'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hl'
      rw [prefixProjection_childExponent, exponentOfCoordinates_coordinates] at hlν
      subst hlν
      rw [lastExponent_childExponent]
      exact Finset.mem_insert_of_mem hc₀
  · obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.mp h
    rw [prefixProjection_childExponent, exponentOfCoordinates_zero] at hlν
    rw [← hlν] at hνpos
    exact absurd hνpos (lt_irrefl _)

/-- **The fiber over the zero prefix.** With the retained children of the output below `max 0 M + 1` and the members
read at their canonical terms at the raised budget, the fiber of the next letters over the zero prefix is the set of
positive canonical terms there. -/
theorem fiberTerms_zero (hS : ∀ c ∈ S, c < max 0 M + 1) (i : Fin s) :
    fiberTerms (nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i) 0 =
      (memberZeroTerms A sign j μ M i).filter (0 < ·) := by
  classical
  refine Finset.Subset.antisymm ?_ (terms0_subset_fiberTerms i)
  intro c hc
  have hchild := fiberTerms_child (fun i ν c hc => memberTermsAt_children i ν hc)
    (fun i c hc => memberZeroTerms_children i hc) hc
  unfold fiberTerms at hc
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hlL, hl0⟩ := Finset.mem_filter.mp hl
  have hlpos := lastExponent_pos ((nextLetters_spec (fun i ν c hc => memberTermsAt_children i ν hc)
    (fun i c hc => memberZeroTerms_children i hc) hlL).1.1) hl0
  have hcoord : exponentCoordinates j.val (0 : Retest.FlagExponent j.val) = 0 := by
    rw [exponentCoordinates_zero_eq]
  rw [hcoord] at hchild
  have hchild' : lastExponent j.val l ∈ (A.core i).tree.children sign j 0 :=
    hchild.resolve_right (ne_of_gt hlpos)
  refine Finset.mem_filter.mpr ⟨?_, hlpos⟩
  unfold nextLetters at hlL
  rcases Finset.mem_union.mp hlL with h | h
  · rcases Finset.mem_union.mp h with h | h
    · unfold childLetters at h
      obtain ⟨c', hc'S, hword⟩ := Finset.mem_biUnion.mp h
      unfold wordLetters at hword
      obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hword
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
      have hlt := childWordLetter_last_lt (A := A) (hS c' hc'S) p q
      refine ((sourcePrefixTruncation (A.core i).tree sign j 0 _).exact_terms _).mpr ⟨hchild', ?_⟩
      show _ < max 0 (memberBudget A ⟨sign, j, μ, M⟩) + 1
      exact hlt.trans_le ((le_max_right 0 _).trans (le_add_of_nonneg_right zero_le_one))
    · obtain ⟨ν', hν', hl'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.mp hl'
      have hν'pos := (parentLetters_spec hν').1.1
      rw [prefixProjection_childExponent, exponentOfCoordinates_coordinates] at hl0
      rw [hl0] at hν'pos
      exact absurd hν'pos (lt_irrefl _)
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp h
    rw [lastExponent_childExponent]
    exact (Finset.mem_filter.mp hc₀).1

end Fibers

section Remainders

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {S : Finset ℝ}

/-- **The remainder over the fiber at a parent letter** is the remainder over the member's canonical terms there, at a
point where the zero child is evaluated if it is not a child. The budget of the transition does not enter. -/
theorem fiber_remainder_eq (hS : ∀ c ∈ S, c < max 0 M + 1) {i : Fin s} {ν : Retest.FlagExponent j.val}
    (hν : ν ∈ parentLetters A sign j μ S i) (E : PacketEvaluation (A.core i) T) (B : ℝ)
    (w : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : 0 ∉ (A.core i).tree.children sign j (exponentCoordinates j.val ν) →
      z ∈ E.domain sign (PacketLabel.child j (exponentCoordinates j.val ν) 0)) :
    transitionRemainderJet E ⟨sign, j, exponentCoordinates j.val ν, B⟩
        (fiberTerms (nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i) ν)
        w z =
      transitionRemainderJet E ⟨sign, j, exponentCoordinates j.val ν, B⟩ (memberTermsAt A sign j μ M i ν) w z := by
  classical
  have sub := fiberTerms_subset_insert_zero (A := A) (M := M) hS hν
  have sup : memberTermsAt A sign j μ M i ν ⊆
      fiberTerms (nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i) ν :=
    terms_subset_fiberTerms hν
  by_cases h0 : (0 : ℝ) ∈ fiberTerms (nextLetters A sign j μ S (memberTermsAt A sign j μ M)
      (memberZeroTerms A sign j μ M) i) ν ∧ (0 : ℝ) ∉ memberTermsAt A sign j μ M i ν
  · have habs : (0 : ℝ) ∉ (A.core i).tree.children sign j (exponentCoordinates j.val ν) := fun hc =>
      h0.2 (mem_memberTermsAt hc (zero_lt_one.trans_le (one_le_memberBudget _)))
    have heq : fiberTerms (nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i) ν =
        insert 0 (memberTermsAt A sign j μ M i ν) :=
      Finset.Subset.antisymm sub (Finset.insert_subset h0.1 sup)
    rw [heq]
    exact transitionRemainderJet_insert_absent E ⟨sign, j, exponentCoordinates j.val ν, B⟩ _ habs w (hz habs)
  · have heq : fiberTerms (nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i) ν =
        memberTermsAt A sign j μ M i ν := by
      refine Finset.Subset.antisymm (fun c hc => ?_) sup
      rcases Finset.mem_insert.mp (sub hc) with rfl | h
      · by_contra hn
        exact h0 ⟨hc, hn⟩
      · exact h
    rw [heq]

/-- **The remainder over the fiber at a parent letter, bounded.** A uniform transition of a member at a parent letter
whose cut is the canonical one at the raised budget bounds the remainder over the fiber of the next letters by its own
bound, on the fringe in its window where the zero child is evaluated if it is not a child. -/
theorem fiber_remainder_bound (hS : ∀ c ∈ S, c < max 0 M + 1) {i : Fin s} {ν : Retest.FlagExponent j.val}
    (hν : ν ∈ parentLetters A sign j μ S i) {ι : Type} {famT : ControlledPacketTests F b R ι}
    {E : ∀ q, PacketEvaluation (A.core i) (famT.test q)} {B : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition famT E ⟨sign, j, exponentCoordinates j.val ν, B⟩ H K)
    (hU : U.truncation.terms = memberTermsAt A sign j μ M i ν) (q : ι)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ R.derivatives) {z : ℂ}
    (hzf : z ∈ ((famT.test q).geometry.room sign j).fringe) (hr : (famT.test q).InWindow H z.re)
    (hz : 0 ∉ (A.core i).tree.children sign j (exponentCoordinates j.val ν) →
      z ∈ (E q).domain sign (PacketLabel.child j (exponentCoordinates j.val ν) 0)) :
    ‖transitionRemainderJet (E q) ⟨sign, j, exponentCoordinates j.val ν, B⟩
        (fiberTerms (nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i) ν)
        w z‖ ≤
      K * Real.exp (-B * (((famT.test q).geometry.determination sign j).scale j z).re) := by
  rw [fiber_remainder_eq hS hν (E q) B w hz, ← hU]
  exact uniformTransition_remainder_estimate U q w hw hzf hr

end Remainders

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.one_le_memberBudget
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.childWordLetter_parent
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.childWord_projected_length_le
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.childWordLetter_negPart_le
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.childWordLetter_last_lt
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fiberTerms_subset_insert_zero
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fiberTerms_zero
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fiber_remainder_eq
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fiber_remainder_bound
