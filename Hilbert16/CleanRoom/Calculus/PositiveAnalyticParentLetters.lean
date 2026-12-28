import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticExponents
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLastBand
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The members' transitions at the parent letters

A parent letter of a prefix is a letter of a completed word of the prefix, or the nonzero prefix of a letter of a completed
word of a retained child. In the second case the nonzero prefixes of the letters of that word form a completed word of
the prefix, since the prefix projection is additive and the letters are positive. So every parent letter is a member
prefix of the prefix (`PositiveAnalytic.parentLetters_mem_sourcePrefixes`), and the demand of the frame and the members
asks the members' transition at it, at the raised budget (`PositiveAnalytic.parentLetter_mem_memberTransitions`).
The raised budget exceeds the budget by the longest completed word times the growth margin of the members' prefixes,
which bounds one minus every child of every member prefix (`PositiveAnalytic.one_sub_child_le_parentGrowthMargin`).
Source: `04-calculus.tex:285–306,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}

private theorem sum_filter_of_zero {α : Type} [AddMonoid α] (L : List α) (p : α → Bool)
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

/-- **Every parent letter is a member prefix.** The coordinates of a parent letter of a prefix lie among the member
prefixes of the prefix. -/
theorem parentLetters_mem_sourcePrefixes {sign : Bool} {j : Fin m} {μ : Space j.val} {S : Finset ℝ} {i : Fin s}
    {ν : Retest.FlagExponent j.val} (hν : ν ∈ parentLetters A sign j μ S i) :
    exponentCoordinates j.val ν ∈ sourcePrefixes A sign j.castSucc μ := by
  classical
  unfold parentLetters at hν
  rcases Finset.mem_union.mp hν with h | h
  · exact wordLetters_mem_sourcePrefixes h
  obtain ⟨himage, hne⟩ := Finset.mem_filter.mp h
  obtain ⟨l, hchildL, rfl⟩ := Finset.mem_image.mp himage
  clear himage h hν
  unfold childLetters at hchildL
  obtain ⟨c, hc, hword⟩ := Finset.mem_biUnion.mp hchildL
  unfold wordLetters at hword
  obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hword
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
  have hfilter : ((p.1.val.map (prefixProjection j.val)).filter (· ≠ 0)).sum =
      (p.1.val.map (prefixProjection j.val)).sum :=
    sum_filter_of_zero _ _ fun a ha => by simpa using ha
  have hw' : (p.1.val.map (prefixProjection j.val)).filter (· ≠ 0) ∈
      completedPrefixCoefficientWords A sign j.castSucc μ := by
    rw [mem_completedPrefixCoefficientWords]
    refine ⟨fun ν' hν' => ?_, ?_⟩
    · obtain ⟨hν'm, hdec⟩ := List.mem_filter.mp hν'
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hν'm
      obtain ⟨q', rfl⟩ := List.mem_iff_get.mp hl'
      have hchild : p.1.val.get q' ∈ childLetters A sign j μ S (p.2.val q') := by
        unfold childLetters
        exact Finset.mem_biUnion.mpr ⟨c, hc, get_mem_wordLetters p q'⟩
      have hpar : prefixProjection j.val (p.1.val.get q') ∈ parentLetters A sign j μ S (p.2.val q') := by
        unfold parentLetters
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hchild, rfl⟩, by simpa using hdec⟩)
      exact (parentLetters_spec hpar).1
    · have hsum := ((mem_completedPrefixCoefficientWords A sign _ _ p.1.val).mp p.1.property).2
      rw [hfilter, ← map_list_sum (prefixProjection j.val)]
      rw [hsum]
      exact prefixProjection_childExponent j.val μ c
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_, hw', ?_⟩)
  exact Finset.mem_image.mpr ⟨prefixProjection j.val (p.1.val.get q),
    List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩, by simpa using hne⟩),
    rfl⟩

/-- The demand of the frame and the members asks the members' transition at every parent letter of a transition of
the output, at the raised budget. -/
theorem parentLetter_mem_memberTransitions {t : TransitionRequest m} {S : Finset ℝ} {i : Fin s}
    {ν : Retest.FlagExponent t.band.val} (hν : ν ∈ parentLetters A t.sign t.band t.prefixValues S i) :
    (⟨t.sign, t.band, exponentCoordinates t.band.val ν, memberBudget A t⟩ : TransitionRequest m) ∈
      memberTransitions A t :=
  List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (parentLetters_mem_sourcePrefixes hν), rfl⟩

/-- The demand of the frame and the members asks the members' transition at the zero prefix of the band of every
transition of the output, at the raised budget. -/
theorem zero_mem_memberTransitions (t : TransitionRequest m) :
    (⟨t.sign, t.band, 0, memberBudget A t⟩ : TransitionRequest m) ∈ memberTransitions A t :=
  List.mem_map.mpr ⟨0, Finset.mem_toList.mpr (zero_mem_sourcePrefixes A t.sign t.band.castSucc t.prefixValues), rfl⟩

/-- **The growth margin.** One minus every child of every member prefix of a transition of the output is at most the
growth margin of the members' prefixes. -/
theorem one_sub_child_le_parentGrowthMargin (t : TransitionRequest m) (e : Fin s)
    {ν : Space t.band.val} (hν : ν ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues) {c : ℝ}
    (hc : c ∈ (A.core e).tree.children t.sign t.band ν) : 1 - c ≤ parentGrowthMargin A t := by
  classical
  have term_le : ∀ e' : Fin s, ∀ ν' ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues,
      |(insert 0 (sourcePrefixTruncation (A.core e').tree t.sign t.band ν' 0).terms).min'
        (Finset.insert_nonempty _ _)| ≤ parentGrowthMargin A t - 1 := by
    intro e' ν' hν'
    have inner := Finset.single_le_sum (f := fun ν'' => |(insert 0 (sourcePrefixTruncation (A.core e').tree t.sign
      t.band ν'' 0).terms).min' (Finset.insert_nonempty _ _)|) (fun _ _ => abs_nonneg _) hν'
    have outer := Finset.single_le_sum (f := fun e'' : Fin s => ∑ ν'' ∈ sourcePrefixes A t.sign t.band.castSucc
      t.prefixValues, |(insert 0 (sourcePrefixTruncation (A.core e'').tree t.sign t.band ν'' 0).terms).min'
        (Finset.insert_nonempty _ _)|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ e')
    beta_reduce at inner outer
    have total : parentGrowthMargin A t = 1 + ∑ e'' : Fin s, ∑ ν'' ∈ sourcePrefixes A t.sign t.band.castSucc
        t.prefixValues, |(insert 0 (sourcePrefixTruncation (A.core e'').tree t.sign t.band ν'' 0).terms).min'
          (Finset.insert_nonempty _ _)| := by
      unfold parentGrowthMargin
      rfl
    rw [total, add_sub_cancel_left]
    exact inner.trans outer
  have one_le : 1 ≤ parentGrowthMargin A t := by
    have := term_le e ν hν
    linarith [abs_nonneg ((insert 0 (sourcePrefixTruncation (A.core e).tree t.sign t.band ν 0).terms).min'
      (Finset.insert_nonempty _ _))]
  by_cases hc1 : c < 1
  · have hterm : c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band ν 0).terms :=
      ((sourcePrefixTruncation (A.core e).tree t.sign t.band ν 0).exact_terms c).mpr
        ⟨hc, by change c < max 0 0 + 1; simpa using hc1⟩
    have hmin := Finset.min'_le (insert 0 (sourcePrefixTruncation (A.core e).tree t.sign t.band ν 0).terms) c
      (Finset.mem_insert_of_mem hterm)
    have := term_le e ν hν
    have habs := neg_abs_le ((insert 0 (sourcePrefixTruncation (A.core e).tree t.sign t.band ν 0).terms).min'
      (Finset.insert_nonempty _ _))
    linarith
  · linarith

/-- The raised budget exceeds the budget by the longest completed word times the growth margin. -/
theorem memberBudget_ge (t : TransitionRequest m) :
    max 0 t.budget + (maxWordLength A t.sign t.band.castSucc t.prefixValues : ℝ) * parentGrowthMargin A t ≤
      memberBudget A t := by
  unfold memberBudget
  linarith

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.parentLetters_mem_sourcePrefixes
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.parentLetter_mem_memberTransitions
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.zero_mem_memberTransitions
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.one_sub_child_le_parentGrowthMargin
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberBudget_ge
