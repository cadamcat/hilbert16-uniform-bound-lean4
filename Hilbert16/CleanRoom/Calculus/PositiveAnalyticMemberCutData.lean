import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedRemainder
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticExponents
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFiberTerms
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticIncrement
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLastBand
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetterCoverage
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowing
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowingThreshold
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The members' non-owning data at their own cuts

The members' non-owning data need not read the members at the canonical cuts of their trees. A uniform transition at a
budget `Mb` cuts every child at most `Mb` and only children below `max 0 Mb + 1`
(`PositiveAnalytic.uniformTransition_mem_terms`, `PositiveAnalytic.uniformTransition_terms_subset_source`), and this is all
the letters read: a letter of a completed word of a retained child of the output has its last exponent below `Mb`
(`PositiveAnalytic.childWordLetter_last_lt`). So with the members read at their own cuts at the member prefixes
(`PositiveAnalytic.memberCutTerms`), the fiber of the next letters over a parent letter lies in the cut and the zero child
(`PositiveAnalytic.fiberTerms_subset_cut`), the fiber over the zero prefix is the positive part of the cut there
(`PositiveAnalytic.fiberTerms_zero_cut`), the letters are covered by the members' own transitions
(`PositiveAnalytic.letter_coverage_cut`), and the weighted next letters are the weighted children of the cuts
(`PositiveAnalytic.weighted_nextLetters_cut`). The increment of the zero prefixes holds at any gap below the positive terms
of the cuts (`PositiveAnalytic.zero_prefix_increment_words_gap`), in particular at the gap of the canonical cut, which
contains them. Hence the members' non-owning data from their bounds at any cuts
(`PositiveAnalytic.nonOwningMemberInputs_of_bounds`), and at every band (`PositiveAnalytic.nonOwningMemberInputs_at_band`).
Source: `03-separation.tex:46–54,132–147`; `04-calculus.tex:141–158,243–313,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ## Terms at the prefixes -/

/-- Terms given at the coordinates of the prefixes, read at the letters. -/
def atLetters {d : ℕ} (T : Fin s → Space d → Finset ℝ) (i : Fin s) (ν : Retest.FlagExponent d) : Finset ℝ :=
  T i (exponentCoordinates d ν)

/-- Terms given at the coordinates of the prefixes, read at the zero prefix. -/
def atZero {d : ℕ} (T : Fin s → Space d → Finset ℝ) (i : Fin s) : Finset ℝ :=
  T i 0

section Cut

variable {C' : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type} {famT : ControlledPacketTests F b R ι}
  {E' : ∀ q, PacketEvaluation C' (famT.test q)} {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}

/-- The terms of the cut of a uniform transition are canonical terms at its budget. -/
theorem uniformTransition_terms_subset_source (U : UniformTransition famT E' t H K) {c : ℝ}
    (hc : c ∈ U.truncation.terms) :
    c ∈ (sourcePrefixTruncation C'.tree t.sign t.band t.prefixValues t.budget).terms := by
  refine ((sourcePrefixTruncation C'.tree t.sign t.band t.prefixValues t.budget).exact_terms c).mpr
    ⟨((U.truncation.exact_terms c).mp hc).1, ?_⟩
  show c < max 0 t.budget + 1
  exact U.truncation_terms c hc

/-- Every child up to the budget is a term of the cut of a uniform transition. -/
theorem uniformTransition_mem_terms (U : UniformTransition famT E' t H K) {c : ℝ}
    (hc : c ∈ C'.tree.children t.sign t.band t.prefixValues) (hle : c ≤ t.budget) : c ∈ U.truncation.terms :=
  (U.truncation.exact_terms c).mpr ⟨hc, hle.trans_lt U.truncation.deeper⟩

end Cut

variable {C : PacketCore Tag F n b} {A : PacketTuple C s}

/-! ## The fibers of the next letters at cuts -/

section Fibers

variable {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {S : Finset ℝ} {cut : Fin s → Space j.val → Finset ℝ}

/-- **The fiber over a parent letter at cuts.** With the retained children of the output below `max 0 M + 1` and the
members read at terms which are children and contain every child up to the raised budget at the member prefixes, the
fiber of the next letters over a parent letter lies in the terms there and the zero child. -/
theorem fiberTerms_subset_cut (hS : ∀ c ∈ S, c < max 0 M + 1)
    (hTc : ∀ i α c, c ∈ cut i α → c ∈ (A.core i).tree.children sign j α)
    (hTge : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ, ∀ c ∈ (A.core i).tree.children sign j α,
      c ≤ memberBudget A ⟨sign, j, μ, M⟩ → c ∈ cut i α)
    {i : Fin s} {ν : Retest.FlagExponent j.val} (hν : ν ∈ parentLetters A sign j μ S i) :
    fiberTerms (nextLetters A sign j μ S (atLetters cut) (atZero cut) i) ν ⊆
      insert 0 (cut i (exponentCoordinates j.val ν)) := by
  classical
  intro c hc
  have hchild := fiberTerms_child (termsν := atLetters cut) (terms0 := atZero cut)
    (fun i ν c hc => hTc i (exponentCoordinates j.val ν) c hc) (fun i c hc => hTc i 0 c hc) hc
  have hνpos := (parentLetters_spec hν).1.1
  have hsrc := parentLetters_mem_sourcePrefixes hν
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
      · exact Finset.mem_insert_of_mem (hTge i _ hsrc _ h' hlt.le)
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

/-- **The fiber over the zero prefix at cuts.** As `fiberTerms_subset_cut`, the fiber of the next letters over the zero
prefix is the set of positive terms at the zero prefix. -/
theorem fiberTerms_zero_cut (hS : ∀ c ∈ S, c < max 0 M + 1)
    (hTc : ∀ i α c, c ∈ cut i α → c ∈ (A.core i).tree.children sign j α)
    (hTge : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ, ∀ c ∈ (A.core i).tree.children sign j α,
      c ≤ memberBudget A ⟨sign, j, μ, M⟩ → c ∈ cut i α) (i : Fin s) :
    fiberTerms (nextLetters A sign j μ S (atLetters cut) (atZero cut) i) 0 = (cut i 0).filter (0 < ·) := by
  classical
  refine Finset.Subset.antisymm ?_ (terms0_subset_fiberTerms (termsν := atLetters cut) (terms0 := atZero cut) i)
  intro c hc
  have hchild := fiberTerms_child (termsν := atLetters cut) (terms0 := atZero cut)
    (fun i ν c hc => hTc i (exponentCoordinates j.val ν) c hc) (fun i c hc => hTc i 0 c hc) hc
  unfold fiberTerms at hc
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hlL, hl0⟩ := Finset.mem_filter.mp hl
  have hlpos := lastExponent_pos ((nextLetters_spec (termsν := atLetters cut) (terms0 := atZero cut)
    (fun i ν c hc => hTc i (exponentCoordinates j.val ν) c hc) (fun i c hc => hTc i 0 c hc) hlL).1.1) hl0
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
      exact hTge i 0 (zero_mem_sourcePrefixes A sign j.castSucc μ) _ hchild' hlt.le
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
  {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {S : Finset ℝ} {cut : Fin s → Space j.val → Finset ℝ}

/-- **The remainder over the fiber at a parent letter at cuts** is the remainder over the terms there, at a point where
the zero child is evaluated if it is not a child. -/
theorem fiber_remainder_eq_cut (hS : ∀ c ∈ S, c < max 0 M + 1)
    (hTc : ∀ i α c, c ∈ cut i α → c ∈ (A.core i).tree.children sign j α)
    (hTge : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ, ∀ c ∈ (A.core i).tree.children sign j α,
      c ≤ memberBudget A ⟨sign, j, μ, M⟩ → c ∈ cut i α)
    {i : Fin s} {ν : Retest.FlagExponent j.val} (hν : ν ∈ parentLetters A sign j μ S i)
    (E : PacketEvaluation (A.core i) T) (B : ℝ) (w : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : 0 ∉ (A.core i).tree.children sign j (exponentCoordinates j.val ν) →
      z ∈ E.domain sign (PacketLabel.child j (exponentCoordinates j.val ν) 0)) :
    transitionRemainderJet E ⟨sign, j, exponentCoordinates j.val ν, B⟩
        (fiberTerms (nextLetters A sign j μ S (atLetters cut) (atZero cut) i) ν) w z =
      transitionRemainderJet E ⟨sign, j, exponentCoordinates j.val ν, B⟩ (cut i (exponentCoordinates j.val ν)) w z := by
  classical
  have sub := fiberTerms_subset_cut hS hTc hTge hν
  have sup : cut i (exponentCoordinates j.val ν) ⊆
      fiberTerms (nextLetters A sign j μ S (atLetters cut) (atZero cut) i) ν :=
    terms_subset_fiberTerms (termsν := atLetters cut) (terms0 := atZero cut) hν
  have hMb0 : (0 : ℝ) ≤ memberBudget A ⟨sign, j, μ, M⟩ := zero_le_one.trans (one_le_memberBudget _)
  by_cases h0 : (0 : ℝ) ∈ fiberTerms (nextLetters A sign j μ S (atLetters cut) (atZero cut) i) ν ∧
      (0 : ℝ) ∉ cut i (exponentCoordinates j.val ν)
  · have habs : (0 : ℝ) ∉ (A.core i).tree.children sign j (exponentCoordinates j.val ν) := fun hc =>
      h0.2 (hTge i _ (parentLetters_mem_sourcePrefixes hν) 0 hc hMb0)
    have heq : fiberTerms (nextLetters A sign j μ S (atLetters cut) (atZero cut) i) ν =
        insert 0 (cut i (exponentCoordinates j.val ν)) :=
      Finset.Subset.antisymm sub (Finset.insert_subset h0.1 sup)
    rw [heq]
    exact transitionRemainderJet_insert_absent E ⟨sign, j, exponentCoordinates j.val ν, B⟩ _ habs w (hz habs)
  · have heq : fiberTerms (nextLetters A sign j μ S (atLetters cut) (atZero cut) i) ν =
        cut i (exponentCoordinates j.val ν) := by
      refine Finset.Subset.antisymm (fun c hc => ?_) sup
      rcases Finset.mem_insert.mp (sub hc) with rfl | h
      · by_contra hn
        exact h0 ⟨hc, hn⟩
      · exact h
    rw [heq]

/-- **The remainder over the fiber at a parent letter at cuts, bounded.** A uniform transition of a member at a parent
letter whose cut has the terms there bounds the remainder over the fiber of the next letters by its own bound, on the
fringe in its window where the zero child is evaluated if it is not a child. -/
theorem fiber_remainder_bound_cut (hS : ∀ c ∈ S, c < max 0 M + 1)
    (hTc : ∀ i α c, c ∈ cut i α → c ∈ (A.core i).tree.children sign j α)
    (hTge : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ, ∀ c ∈ (A.core i).tree.children sign j α,
      c ≤ memberBudget A ⟨sign, j, μ, M⟩ → c ∈ cut i α)
    {i : Fin s} {ν : Retest.FlagExponent j.val} (hν : ν ∈ parentLetters A sign j μ S i) {ι : Type}
    {famT : ControlledPacketTests F b R ι} {E : ∀ q, PacketEvaluation (A.core i) (famT.test q)} {B : ℝ}
    {H : RateThreshold m} {K : ℝ} (U : UniformTransition famT E ⟨sign, j, exponentCoordinates j.val ν, B⟩ H K)
    (hU : U.truncation.terms = cut i (exponentCoordinates j.val ν)) (q : ι)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ R.derivatives) {z : ℂ}
    (hzf : z ∈ ((famT.test q).geometry.room sign j).fringe) (hr : (famT.test q).InWindow H z.re)
    (hz : 0 ∉ (A.core i).tree.children sign j (exponentCoordinates j.val ν) →
      z ∈ (E q).domain sign (PacketLabel.child j (exponentCoordinates j.val ν) 0)) :
    ‖transitionRemainderJet (E q) ⟨sign, j, exponentCoordinates j.val ν, B⟩
        (fiberTerms (nextLetters A sign j μ S (atLetters cut) (atZero cut) i) ν) w z‖ ≤
      K * Real.exp (-B * (((famT.test q).geometry.determination sign j).scale j z).re) := by
  rw [fiber_remainder_eq_cut hS hTc hTge hν (E q) B w hz, ← hU]
  exact uniformTransition_remainder_estimate U q w hw hzf hr

end Remainders

/-! ## The members at their own cuts -/

variable {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

open Classical in
/-- **The members' cuts at the member prefixes.** The terms of every member's transition at a member prefix of a
transition of the output, and none elsewhere. -/
def memberCutTerms {sign : Bool} {j : Fin m} {μ : Space j.val} {Mb : ℝ}
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ, (⟨sign, j, ν, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    (i : Fin s) (α : Space j.val) : Finset ℝ :=
  if hα : α ∈ sourcePrefixes A sign j.castSucc μ then ((Bd i).transition _ (htr α hα)).truncation.terms else ∅

theorem memberCutTerms_of_mem {sign : Bool} {j : Fin m} {μ : Space j.val} {Mb : ℝ}
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ, (⟨sign, j, ν, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    {i : Fin s} {α : Space j.val} (hα : α ∈ sourcePrefixes A sign j.castSucc μ) :
    memberCutTerms fam E Bd htr i α = ((Bd i).transition _ (htr α hα)).truncation.terms := by
  unfold memberCutTerms
  rw [dif_pos hα]

theorem memberCutTerms_children {sign : Bool} {j : Fin m} {μ : Space j.val} {Mb : ℝ}
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ, (⟨sign, j, ν, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    {i : Fin s} {α : Space j.val} {c : ℝ} (hc : c ∈ memberCutTerms fam E Bd htr i α) :
    c ∈ (A.core i).tree.children sign j α := by
  by_cases hα : α ∈ sourcePrefixes A sign j.castSucc μ
  · rw [memberCutTerms_of_mem fam E Bd htr hα] at hc
    exact ((((Bd i).transition _ (htr α hα)).truncation.exact_terms c).mp hc).1
  · unfold memberCutTerms at hc
    rw [dif_neg hα] at hc
    simp at hc

theorem memberCutTerms_ge {sign : Bool} {j : Fin m} {μ : Space j.val} {Mb : ℝ}
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ, (⟨sign, j, ν, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    {i : Fin s} {α : Space j.val} (hα : α ∈ sourcePrefixes A sign j.castSucc μ) {c : ℝ}
    (hc : c ∈ (A.core i).tree.children sign j α) (hle : c ≤ Mb) : c ∈ memberCutTerms fam E Bd htr i α := by
  rw [memberCutTerms_of_mem fam E Bd htr hα]
  exact uniformTransition_mem_terms _ hc hle

/-- **The coverage of the zero prefixes and of the letters at the members' cuts.** As `letter_coverage`, with the
members read at their own cuts at the member prefixes, for any cuts. -/
theorem letter_coverage_cut {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {S : Finset ℝ}
    (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (zeroAt : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        0 ∉ (A.core i).tree.children sign j ν → z ∈ (E i q).domain sign (PacketLabel.child j ν 0))
    {H : RateThreshold m} (hH : ∀ i (P : FreePath F) u, H.Ready P u → (Bd i).threshold.Ready P u) :
    (∀ q i, (fam.test q).admittedRegion H sign j .fringe ⊆ (E i q).domain sign ⟨j.castSucc, 0⟩) ∧
    (∀ q i, (fam.test q).admittedRegion H sign j .fringe ⊆ (E i q).domain sign ⟨⟨j.val + 1, by omega⟩, 0⟩) ∧
    (∀ q i, ∀ ν ∈ parentLetters A sign j μ S i, (fam.test q).admittedRegion H sign j .fringe ⊆
      (E i q).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩) ∧
    (∀ q i, ∀ l ∈ nextLetters A sign j μ S (atLetters (memberCutTerms fam E Bd htr))
        (atZero (memberCutTerms fam E Bd htr)) i,
      (fam.test q).admittedRegion H sign j .fringe ⊆
        (E i q).domain sign ⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) l⟩) := by
  classical
  have hTc : ∀ i α c, c ∈ memberCutTerms fam E Bd htr i α → c ∈ (A.core i).tree.children sign j α :=
    fun i α c hc => memberCutTerms_children fam E Bd htr hc
  have hTge : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ, ∀ c ∈ (A.core i).tree.children sign j α,
      c ≤ memberBudget A ⟨sign, j, μ, M⟩ → c ∈ memberCutTerms fam E Bd htr i α :=
    fun i α hα c hc hle => memberCutTerms_ge fam E Bd htr hα hc hle
  have reg : ∀ q i, ∀ z ∈ (fam.test q).admittedRegion H sign j .fringe,
      z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe :=
    fun q i z hz => ⟨hz.1, hz.2.1, hH i _ _ hz.2.2⟩
  have h0src := zero_mem_sourcePrefixes A sign j.castSucc μ
  have hMb0 : (0 : ℝ) ≤ memberBudget A ⟨sign, j, μ, M⟩ := zero_le_one.trans (one_le_memberBudget _)
  have paid : ∀ q i, ∀ ν (hν : ν ∈ sourcePrefixes A sign j.castSucc μ),
      ∀ z ∈ (fam.test q).admittedRegion H sign j .fringe,
      z ∈ (E i q).domain sign ⟨j.castSucc, ν⟩ ∧
        ∀ c ∈ memberCutTerms fam E Bd htr i ν, z ∈ (E i q).domain sign (PacketLabel.child j ν c) := by
    intro q i ν hν z hz
    have p := transition_paid_domains (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m)
      ((Bd i).transition _ (htr ν hν)).truncation.terms (((Bd i).transition _ (htr ν hν)).evaluation q)
      (reg q i z hz)
    refine ⟨p.1, fun c hc => p.2 c ?_⟩
    rw [← memberCutTerms_of_mem fam E Bd htr hν]
    exact hc
  have zeroChild : ∀ q i, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion H sign j .fringe, z ∈ (E i q).domain sign (PacketLabel.child j ν 0) := by
    intro q i ν hν z hz
    by_cases h0 : (0 : ℝ) ∈ (A.core i).tree.children sign j ν
    · exact (paid q i ν hν z hz).2 0 (hTge i ν hν 0 h0 hMb0)
    · exact zeroAt i q ν hν z (reg q i z hz) h0
  refine ⟨fun q i z hz => (paid q i 0 h0src z hz).1, ?_, ?_, ?_⟩
  · intro q i z hz
    rw [← child_zero_zero j]
    exact zeroChild q i 0 h0src z hz
  · intro q i ν hν z hz
    exact (paid q i _ (parentLetters_mem_sourcePrefixes hν) z hz).1
  · intro q i l hl z hz
    rw [nextLetter_label l]
    have hfib : lastExponent j.val l ∈ fiberTerms (nextLetters A sign j μ S (atLetters (memberCutTerms fam E Bd htr))
        (atZero (memberCutTerms fam E Bd htr)) i) (prefixProjection j.val l) := by
      unfold fiberTerms
      exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, rfl⟩, rfl⟩
    by_cases hz0 : prefixProjection j.val l = 0
    · rw [hz0] at hfib
      rw [fiberTerms_zero_cut hS hTc hTge i] at hfib
      have hc := (Finset.mem_filter.mp hfib).1
      have hcoord : exponentCoordinates j.val (prefixProjection j.val l) = 0 := by
        rw [hz0, exponentCoordinates_zero_eq]
      rw [hcoord]
      exact (paid q i 0 h0src z hz).2 _ hc
    · have hpar := nextLetters_prefix hl hz0
      have hsrc := parentLetters_mem_sourcePrefixes hpar
      rcases Finset.mem_insert.mp (fiberTerms_subset_cut hS hTc hTge hpar hfib) with h | h
      · rw [h]
        exact zeroChild q i _ hsrc z hz
      · exact (paid q i _ hsrc z hz).2 _ h

/-- The last exponent of a next letter at the members' cuts is a term of the cut at its prefix, or the absent zero child
there. -/
theorem nextLetter_last_cases_cut {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {S : Finset ℝ}
    (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    {i : Fin s} {l : Retest.FlagExponent (j.val + 1)}
    (hl : l ∈ nextLetters A sign j μ S (atLetters (memberCutTerms fam E Bd htr))
      (atZero (memberCutTerms fam E Bd htr)) i) :
    lastExponent j.val l ∈ memberCutTerms fam E Bd htr i (exponentCoordinates j.val (prefixProjection j.val l)) ∨
      (lastExponent j.val l = 0 ∧
        (0 : ℝ) ∉ (A.core i).tree.children sign j (exponentCoordinates j.val (prefixProjection j.val l))) := by
  classical
  have hTc : ∀ i α c, c ∈ memberCutTerms fam E Bd htr i α → c ∈ (A.core i).tree.children sign j α :=
    fun i α c hc => memberCutTerms_children fam E Bd htr hc
  have hTge : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ, ∀ c ∈ (A.core i).tree.children sign j α,
      c ≤ memberBudget A ⟨sign, j, μ, M⟩ → c ∈ memberCutTerms fam E Bd htr i α :=
    fun i α hα c hc hle => memberCutTerms_ge fam E Bd htr hα hc hle
  have hMb0 : (0 : ℝ) ≤ memberBudget A ⟨sign, j, μ, M⟩ := zero_le_one.trans (one_le_memberBudget _)
  have hfib : lastExponent j.val l ∈ fiberTerms (nextLetters A sign j μ S (atLetters (memberCutTerms fam E Bd htr))
      (atZero (memberCutTerms fam E Bd htr)) i) (prefixProjection j.val l) := by
    unfold fiberTerms
    exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, rfl⟩, rfl⟩
  by_cases hz0 : prefixProjection j.val l = 0
  · rw [hz0] at hfib
    rw [fiberTerms_zero_cut hS hTc hTge i] at hfib
    left
    rw [hz0, exponentCoordinates_zero_eq]
    exact (Finset.mem_filter.mp hfib).1
  · have hpar := nextLetters_prefix hl hz0
    rcases Finset.mem_insert.mp (fiberTerms_subset_cut hS hTc hTge hpar hfib) with h | h
    · by_cases hch : (0 : ℝ) ∈ (A.core i).tree.children sign j (exponentCoordinates j.val (prefixProjection j.val l))
      · left
        rw [h]
        exact hTge i _ (parentLetters_mem_sourcePrefixes hpar) 0 hch hMb0
      · exact Or.inr ⟨h, hch⟩
    · exact Or.inl h

/-- **The weighted next letters at the members' cuts.** As `weighted_nextLetters`, with the members read at their own
cuts at the member prefixes and their weighted children there losing at most a rate `ρ` of their exponents. -/
theorem weighted_nextLetters_cut {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {S : Finset ℝ}
    (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    {ρ : ℝ} (N : ℕ) (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ O.derivatives)
    (zeroAt : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        0 ∉ (A.core i).tree.children sign j ν → z ∈ (E i q).domain sign (PacketLabel.child j ν 0))
    (each : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ, ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ c ∈ memberCutTerms fam E Bd htr i α,
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w ∈ O.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re)) :
    ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ l ∈ nextLetters A sign j μ S (atLetters (memberCutTerms fam E Bd htr))
          (atZero (memberCutTerms fam E Bd htr)) i,
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          ‖weightedJet (E i q) sign j l w z‖ ≤
            Mc * Real.exp (-(lastExponent j.val l - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re) := by
  classical
  obtain ⟨Mc, Hw, hMc, hHw, hw⟩ := exists_finite_common_bound
    ((Finset.univ : Finset (Fin s)) ×ˢ sourcePrefixes A sign j.castSucc μ) fam.threshold.comparisons
    (fun x c Hw => ∀ q, ∀ c' ∈ memberCutTerms fam E Bd htr x.1 x.2,
      ∀ z ∈ (fam.test q).admittedRegion (Bd x.1).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
      ∀ w ∈ O.derivatives,
        ‖((wordSplits w).map fun qp => transitionWeightJet (E x.1 q) sign j c' qp.1 z *
          ((E x.1 q).raw sign (PacketLabel.child j x.2 c')).jet qp.2 z).sum‖ ≤
            c * Real.exp (-(c' - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re))
    (fun x c c' Hw hcc' hP q c'' hc'' z hz hr w hw =>
      (hP q c'' hc'' z hz hr w hw).trans (mul_le_mul_of_nonneg_right hcc' (Real.exp_pos _).le))
    (fun x c Hw Hw' sub hP q c'' hc'' z hz hr w hw => hP q c'' hc'' z hz (fun e he => hr e (sub e he)) w hw)
    (fun x hx => each x.1 x.2 (Finset.mem_product.mp hx).2)
  refine ⟨Mc, Hw, hMc, hHw, ?_⟩
  intro q i l hl z hz hr w hwl
  have hαsrc : exponentCoordinates j.val (prefixProjection j.val l) ∈ sourcePrefixes A sign j.castSucc μ := by
    by_cases hz0 : prefixProjection j.val l = 0
    · rw [hz0, exponentCoordinates_zero_eq]
      exact zero_mem_sourcePrefixes A sign j.castSucc μ
    · exact parentLetters_mem_sourcePrefixes (nextLetters_prefix hl hz0)
  have hmem : (i, exponentCoordinates j.val (prefixProjection j.val l)) ∈
      (Finset.univ : Finset (Fin s)) ×ˢ sourcePrefixes A sign j.castSucc μ :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, hαsrc⟩
  have hjet : weightedJet (E i q) sign j l w z =
      ((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j (lastExponent j.val l) qp.1 z *
        ((E i q).raw sign (PacketLabel.child j (exponentCoordinates j.val (prefixProjection j.val l))
          (lastExponent j.val l))).jet qp.2 z).sum := by
    unfold weightedJet
    rw [nextLetter_label l]
  rw [hjet]
  rcases nextLetter_last_cases_cut fam E Bd hS htr hl with hc | ⟨h0, habs⟩
  · exact hw _ hmem q _ hc z hz hr w (words w hwl)
  · have hdom := zeroAt i q _ hαsrc z hz habs
    rw [h0]
    have hpt : ∀ qp : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)),
        transitionWeightJet (E i q) sign j 0 qp.1 z *
          ((E i q).raw sign (PacketLabel.child j (exponentCoordinates j.val (prefixProjection j.val l)) 0)).jet
            qp.2 z = 0 := fun qp => by
      rw [absent_child_jet (E i q) habs qp.2 hdom, mul_zero]
    simp only [hpt, List.map_const', List.sum_replicate, smul_zero, norm_zero]
    exact mul_nonneg hMc (Real.exp_pos _).le

variable {R' : PacketRequest m n k b}

/-- **The increment of the zero prefixes along every word, at a gap.** As `zero_prefix_increment_words`, at any gap
`cg` at most every positive term of the members' cuts at the zero prefix, with the weighted positive children losing at
most `cg / 2` of their exponents: the increment is at most one constant times `exp (-min (cg / 2) 1 · Re Z_(j,j))`. -/
theorem zero_prefix_increment_words_gap (sign : Bool) (j : Fin m) {Mb : ℝ} (hMb : 1 ≤ Mb)
    (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zero : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      0 ∉ (A.core i).tree.children sign j 0 → z ∈ (E i q).domain sign (PacketLabel.child j 0 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, Mb⟩ ((Bd i).transition _ ht).truncation.terms Kc Hc)
    {cg : ℝ} (hcgle : ∀ i v, v ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·) → cg ≤ v)
    (weighted : ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·),
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - cg / 2) * (((fam.test q).geometry.determination sign j).scale j z).re)) :
    ∃ (Hi : RateThreshold m) (Cinc : ℝ), 0 ≤ Cinc ∧
      (∀ e ∈ Hi.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ z ∈ (fam.test q).admittedRegion Hi sign j .fringe,
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
          ‖((E i q).raw sign ⟨j.castSucc, 0⟩).jet w z - ((E i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z‖ ≤
            Cinc * Real.exp (-min (cg / 2) 1 * (((fam.test q).geometry.determination sign j).scale j z).re) := by
  classical
  let trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb := fun i => ((Bd i).transition _ ht).truncation
  choose Kc Hc hKc hHc hcl using cleaned
  obtain ⟨Mc, Hw, hMc, hHw, hw⟩ := weighted
  let Hi : RateThreshold m :=
    ⟨((List.finRange s).flatMap fun i => (Bd i).threshold.comparisons ++ (Hc i).comparisons) ++ Hw.comparisons⟩
  have rBd : ∀ i (P : FreePath F) u, Hi.Ready P u → (Bd i).threshold.Ready P u := fun i P u hr e he =>
    hr e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _ he⟩))
  have rHc : ∀ i (P : FreePath F) u, Hi.Ready P u → (Hc i).Ready P u := fun i P u hr e he =>
    hr e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_right _ he⟩))
  have rHw : ∀ (P : FreePath F) u, Hi.Ready P u → Hw.Ready P u := fun P u hr e he =>
    hr e (List.mem_append_right _ he)
  set gap := min (cg / 2) 1 with hgap
  set Cinc : ℝ := ∑ i, (Kc i + ((trunc i).terms.filter (0 < ·)).card * Mc) with hCinc
  have hterm0 : ∀ i, 0 ≤ Kc i + ((trunc i).terms.filter (0 < ·)).card * Mc := fun i =>
    add_nonneg (hKc i) (mul_nonneg (Nat.cast_nonneg _) hMc)
  refine ⟨Hi, Cinc, Finset.sum_nonneg fun i _ => hterm0 i, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h1
      rcases List.mem_append.mp h3 with h4 | h5
      · exact (Bd i).threshold_expressions e h4
      · exact hHc i e h5
    · exact hHw e h2
  intro q i z hz w hwlen
  have hdom := (fam.test q).admittedRegion_subset_domain Hi sign j .fringe hz
  have hX : 0 ≤ (((fam.test q).geometry.determination sign j).scale j z).re :=
    (scale_re_pos_of_room (fam.test q).geometry (le_refl j) hdom).le
  set X := (((fam.test q).geometry.determination sign j).scale j z).re with hXdef
  have hgap_le_Mb : gap ≤ Mb := (min_le_right _ _).trans hMb
  have hEgap : 0 ≤ Real.exp (-gap * X) := (Real.exp_pos _).le
  have hzBd : z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe :=
    ⟨hz.1, hz.2.1, rBd i _ _ hz.2.2⟩
  have hzHc : z ∈ (fam.test q).admittedRegion (Hc i) sign j .fringe := ⟨hz.1, hz.2.1, rHc i _ _ hz.2.2⟩
  have hP : (0 : ℝ) ∉ (trunc i).terms.filter (0 < ·) := by
    simp only [Finset.mem_filter, lt_irrefl, and_false, not_false_eq_true]
  rw [zero_prefix_sub_next_zero (E i q) sign j Mb _ hP w z]
  have hrem : ‖transitionRemainderJet (E i q) ⟨sign, j, 0, Mb⟩ (insert 0 ((trunc i).terms.filter (0 < ·))) w z‖ ≤
      Kc i * Real.exp (-gap * X) := by
    have h0 : 0 ≤ Mb := le_trans zero_le_one hMb
    rw [transitionRemainderJet_insert_zero (E i q) (⟨sign, j, 0, Mb⟩ : TransitionRequest m) (trunc i) h0 w
      (fun hn => zero i q z hzBd hn)]
    refine (hcl i q z hzHc w (words w hwlen)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hKc i))
    have := mul_le_mul_of_nonneg_right hgap_le_Mb hX
    change -Mb * X ≤ -gap * X
    linarith
  have hsum : ‖∑ c ∈ (trunc i).terms.filter (0 < ·), ((wordSplits w).map fun qp =>
      transitionWeightJet (E i q) sign j c qp.1 z * ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
      ((trunc i).terms.filter (0 < ·)).card * Mc * Real.exp (-gap * X) := by
    refine (norm_sum_le _ _).trans ?_
    have hle : ∀ c ∈ (trunc i).terms.filter (0 < ·), ‖((wordSplits w).map fun qp =>
        transitionWeightJet (E i q) sign j c qp.1 z * ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
        Mc * Real.exp (-gap * X) := by
      intro c hc
      refine (hw q i c hc z hzBd (rHw _ _ hz.2.2) w hwlen).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMc)
      show -(c - cg / 2) * X ≤ -gap * X
      have hcg' : cg ≤ c := hcgle i c hc
      have hg2 : gap ≤ cg / 2 := min_le_left _ _
      have := mul_le_mul_of_nonneg_right (show gap ≤ c - cg / 2 by linarith) hX
      linarith
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hi : Kc i + ((trunc i).terms.filter (0 < ·)).card * Mc ≤ Cinc :=
    Finset.single_le_sum (f := fun i => Kc i + ((trunc i).terms.filter (0 < ·)).card * Mc)
      (fun i _ => hterm0 i) (Finset.mem_univ i)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Kc i * Real.exp (-gap * X) + ((trunc i).terms.filter (0 < ·)).card * Mc * Real.exp (-gap * X) :=
        add_le_add hrem hsum
    _ = (Kc i + ((trunc i).terms.filter (0 < ·)).card * Mc) * Real.exp (-gap * X) := by ring
    _ ≤ Cinc * Real.exp (-gap * X) := mul_le_mul_of_nonneg_right hi hEgap

variable (h : R'.Refines O) (htay : R'.taylorOrder = O.taylorOrder)

/-- **The members' non-owning data from their bounds at any cuts.** On the weakening of a family on which every member
has differentiated bounds at its transitions `⟨sign, j, ν, memberBudget⟩` at every member prefix `ν` of a transition of
the output at the prefix `μ` and budget `M`, at any cuts, with the retained children `S` of the output below
`max 0 M + 1` and every word up to the weakened request's longest: the members' non-owning data at `μ`, `M` and `S`
hold, given the members' cleaned transitions at the zero prefix at their cuts, the domain of the absent zero child at
the member prefixes on the fringe and the members' weighted children of their cuts at every member prefix losing at most
the rate `memberChildRate` of their exponents. -/
theorem nonOwningMemberInputs_of_bounds (H : RegularOperation A B) {sign : Bool} {j : Fin m}
    {μ : Space j.val} {M : ℝ} {S : Finset ℝ} (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zeroAt : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        0 ∉ (A.core i).tree.children sign j ν → z ∈ (E i q).domain sign (PacketLabel.child j ν 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, memberBudget A ⟨sign, j, μ, M⟩⟩
        ((Bd i).transition _ (htr 0 (zero_mem_sourcePrefixes A sign j.castSucc μ))).truncation.terms Kc Hc)
    (weighted : ∀ i α (hα : α ∈ sourcePrefixes A sign j.castSucc μ), ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ c ∈ ((Bd i).transition _ (htr α hα)).truncation.terms,
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w ∈ O.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - memberChildRate H S sign j μ M (R'.derivatives.sup List.length)) *
                (((fam.test q).geometry.determination sign j).scale j z).re)) :
    NonOwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j μ M S := by
  classical
  set N := R'.derivatives.sup List.length
  set Mb := memberBudget A ⟨sign, j, μ, M⟩
  set ρ := memberChildRate H S sign j μ M N
  have h0src := zero_mem_sourcePrefixes A sign j.castSucc μ
  have hMb0 : 0 ≤ Mb := zero_le_one.trans (one_le_memberBudget _)
  have hcut : ∀ i α (hα : α ∈ sourcePrefixes A sign j.castSucc μ),
      ((Bd i).transition _ (htr α hα)).truncation.terms = memberCutTerms fam E Bd htr i α :=
    fun i α hα => (memberCutTerms_of_mem fam E Bd htr hα).symm
  have hTc : ∀ i α c, c ∈ memberCutTerms fam E Bd htr i α → c ∈ (A.core i).tree.children sign j α :=
    fun i α c hc => memberCutTerms_children fam E Bd htr hc
  have hTge : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ, ∀ c ∈ (A.core i).tree.children sign j α,
      c ≤ Mb → c ∈ memberCutTerms fam E Bd htr i α :=
    fun i α hα c hc hle => memberCutTerms_ge fam E Bd htr hα hc hle
  have hXpos : ∀ (H₀ : RateThreshold m) q, ∀ z ∈ (fam.test q).admittedRegion H₀ sign j .fringe,
      0 ≤ (((fam.test q).geometry.determination sign j).scale j z).re := fun H₀ q z hz =>
    (scale_re_pos_of_room (fam.test q).geometry (le_refl j)
      ((fam.test q).admittedRegion_subset_domain H₀ sign j .fringe hz)).le
  have weightedCut : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ, ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ c ∈ memberCutTerms fam E Bd htr i α,
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w ∈ O.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re) := by
    intro i α hα
    obtain ⟨Mc, Hw', h1, h2, h3⟩ := weighted i α hα
    exact ⟨Mc, Hw', h1, h2, fun q c hc => h3 q c (by rw [hcut i α hα]; exact hc)⟩
  let Xs : Finset (Fin s × Space j.val) := (Finset.univ : Finset (Fin s)) ×ˢ sourcePrefixes A sign j.castSucc μ
  -- the weighted children of the cuts of all members at all member prefixes
  obtain ⟨Mw, Hw, hMw, hHw, hW⟩ := exists_finite_common_bound Xs fam.threshold.comparisons
    (fun x c Hw => ∀ q, ∀ c' ∈ memberCutTerms fam E Bd htr x.1 x.2,
      ∀ z ∈ (fam.test q).admittedRegion (Bd x.1).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
      ∀ w ∈ O.derivatives,
        ‖((wordSplits w).map fun qp => transitionWeightJet (E x.1 q) sign j c' qp.1 z *
          ((E x.1 q).raw sign (PacketLabel.child j x.2 c')).jet qp.2 z).sum‖ ≤
            c * Real.exp (-(c' - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re))
    (fun x c c' Hw hcc' hP q c'' hc'' z hz hr w hw =>
      (hP q c'' hc'' z hz hr w hw).trans (mul_le_mul_of_nonneg_right hcc' (Real.exp_pos _).le))
    (fun x c Hw Hw' sub hP q c'' hc'' z hz hr w hw => hP q c'' hc'' z hz (fun e he => hr e (sub e he)) w hw)
    (fun x hx => weightedCut x.1 x.2 (Finset.mem_product.mp hx).2)
  -- the growth of the parents of all members at all member prefixes
  obtain ⟨Mg₀, Hp, hMg₀, hHp, hPG⟩ := exists_finite_common_bound Xs fam.threshold.comparisons
    (fun x c Hp => ∀ q, ∀ z ∈ (fam.test q).admittedRegion Hp sign j .fringe, ∀ w ∈ O.derivatives,
      ‖((E x.1 q).raw sign ⟨j.castSucc, x.2⟩).jet w z‖ ≤
        c * Real.exp (parentGrowthMargin A ⟨sign, j, μ, M⟩ * (((fam.test q).geometry.determination sign j).scale j z).re))
    (fun x c c' Hp hcc' hP q z hz w hw =>
      (hP q z hz w hw).trans (mul_le_mul_of_nonneg_right hcc' (Real.exp_pos _).le))
    (fun x c Hp Hp' sub hP q z hz w hw => hP q z ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (sub e he)⟩ w hw)
    (by
      intro x hx
      have hα := (Finset.mem_product.mp hx).2
      obtain ⟨Mg, Hq, hMg, hHq, hb⟩ := parent_growth_at_margin ⟨sign, j, μ, M⟩ x.1 hα
        ((Bd x.1).transition _ (htr x.2 hα)) (Bd x.1).constant_positive.le hMb0 (Bd x.1).threshold_expressions
        (memberChildRate_le_one H S sign j μ M N) (Bd x.1).threshold_expressions
        ⟨Mw, Hw, hMw, hHw, fun q c hc z hz hr w hw =>
          hW x hx q c (by rw [← hcut x.1 x.2 hα]; exact hc) z hz hr w hw⟩
      exact ⟨Mg, Hq, zero_le_one.trans hMg, hHq, hb⟩)
  -- the cleaned transitions and the increment at the zero prefix, at the gap of the canonical cut
  choose Kc Hc hKc hHc hcl using cleaned
  obtain ⟨-, hcgle⟩ := childrenGap_spec (fun i => sourcePrefixTruncation (A.core i).tree sign j 0 Mb)
  obtain ⟨Hi, Cinc, _, hHi, hinc⟩ := zero_prefix_increment_words_gap fam E Bd sign j (one_le_memberBudget _)
    (htr 0 h0src) words (fun i q z hz h0 => zeroAt i q 0 h0src z hz h0)
    (fun i => ⟨Kc i, Hc i, hKc i, hHc i, hcl i⟩)
    (fun i v hv => hcgle i v (Finset.mem_filter.mpr
      ⟨uniformTransition_terms_subset_source ((Bd i).transition _ (htr 0 h0src)) (Finset.mem_filter.mp hv).1,
        (Finset.mem_filter.mp hv).2⟩))
    ⟨Mw, Hw, hMw, hHw, fun q i c hc z hz hr w hw => by
      have hc' : c ∈ memberCutTerms fam E Bd htr i 0 := by
        rw [← hcut i 0 h0src]
        exact (Finset.mem_filter.mp hc).1
      exact (hW (i, 0) (Finset.mem_product.mpr ⟨Finset.mem_univ _, h0src⟩) q c hc' z hz hr w (words w hw)).trans
        (exp_rate_mono hMw (memberChildRate_le_gap H S sign j μ M N) (hXpos _ q z hz))⟩
  -- one threshold
  let Hth : RateThreshold m :=
    ⟨((List.finRange s).flatMap fun i => (Bd i).threshold.comparisons ++ (Hc i).comparisons) ++
      (Hi.comparisons ++ Hp.comparisons)⟩
  have rBd : ∀ i (P : FreePath F) u, Hth.Ready P u → (Bd i).threshold.Ready P u := fun i P u hr e he =>
    hr e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _ he⟩))
  have rHc : ∀ i (P : FreePath F) u, Hth.Ready P u → (Hc i).Ready P u := fun i P u hr e he =>
    hr e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_right _ he⟩))
  have rHi : ∀ (P : FreePath F) u, Hth.Ready P u → Hi.Ready P u := fun P u hr e he =>
    hr e (List.mem_append_right _ (List.mem_append_left _ he))
  have rHp : ∀ (P : FreePath F) u, Hth.Ready P u → Hp.Ready P u := fun P u hr e he =>
    hr e (List.mem_append_right _ (List.mem_append_right _ he))
  have reg : ∀ H₀ : RateThreshold m, (∀ (P : FreePath F) u, Hth.Ready P u → H₀.Ready P u) → ∀ q,
      ((fam.weaken h htay).test q).admittedRegion Hth sign j .fringe ⊆
        (fam.test q).admittedRegion H₀ sign j .fringe :=
    fun H₀ hr q => admittedRegion_weaken h (T := fam.test q) (fun u hu => hr _ u hu) sign j .fringe
  have cov := letter_coverage_cut fam E Bd hS htr zeroAt rBd
  -- the constants
  set Kρ : ℝ := ∑ i, (Kc i + (Bd i).constant)
  have hKle : ∀ i, Kc i ≤ Kρ ∧ (Bd i).constant ≤ Kρ := fun i => by
    have hsum : Kc i + (Bd i).constant ≤ Kρ := Finset.single_le_sum (f := fun i => Kc i + (Bd i).constant)
      (fun i _ => add_nonneg (hKc i) (Bd i).constant_positive.le) (Finset.mem_univ i)
    have h1 := hKc i
    have h2 := (Bd i).constant_positive.le
    exact ⟨by linarith, by linarith⟩
  have hKρ0 : 0 ≤ Kρ := Finset.sum_nonneg fun i _ => add_nonneg (hKc i) (Bd i).constant_positive.le
  obtain ⟨Mn, Hn, hMn, hHn, hnext⟩ := weighted_nextLetters_cut fam E Bd hS htr N words zeroAt weightedCut
  refine ⟨Hth, atLetters (memberCutTerms fam E Bd htr), atZero (memberCutTerms fam E Bd htr), Cinc,
    memberZeroGap A sign j μ M, Kρ, max 1 Mg₀, parentGrowthMargin A ⟨sign, j, μ, M⟩, Mb, ?_,
    fun i ν c hc => hTc i (exponentCoordinates j.val ν) c hc, fun i c hc => hTc i 0 c hc,
    memberZeroGap_pos A sign j μ M, hKρ0, le_max_left _ _, zero_le_one.trans (one_le_parentGrowthMargin _),
    memberBudget_ge (A := A) ⟨sign, j, μ, M⟩,
    fun q i z hz => cov.1 q i (reg _ (fun _ _ h => h) q hz),
    fun q i z hz => cov.2.1 q i (reg _ (fun _ _ h => h) q hz),
    fun q i ν hν z hz => cov.2.2.1 q i ν hν (reg _ (fun _ _ h => h) q hz),
    fun q i l hl z hz => cov.2.2.2 q i l hl (reg _ (fun _ _ h => h) q hz), ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h1
      rcases List.mem_append.mp h3 with h4 | h5
      · exact (Bd i).threshold_expressions e h4
      · exact hHc i e h5
    · rcases List.mem_append.mp h2 with h6 | h7
      · exact hHi e h6
      · exact hHp e h7
  · -- the increment along every word
    intro q i z hz w hw
    exact hinc q i z (reg _ rHi q hz) w hw
  · -- the remainder at the zero prefix
    intro q i z hz w hw
    have hzB := reg _ (rBd i) q hz
    have hfib := fiberTerms_zero_cut (S := S) hS hTc hTge i
    have heq := transitionRemainderJet_insert_zero (E i q) (⟨sign, j, 0, Mb⟩ : TransitionRequest m)
      ((Bd i).transition _ (htr 0 h0src)).truncation hMb0 w (fun hn => zeroAt i q 0 h0src z hzB hn)
    have hb := hcl i q z (reg _ (rHc i) q hz) w (words w hw)
    calc ‖transitionRemainderJet ((E i q).weaken h) ⟨sign, j, 0, Mb⟩
          (insert 0 (fiberTerms (nextLetters A sign j μ S (atLetters (memberCutTerms fam E Bd htr))
            (atZero (memberCutTerms fam E Bd htr)) i) 0)) w z‖
        = ‖transitionRemainderJet (E i q) ⟨sign, j, 0, Mb⟩
            (((Bd i).transition _ (htr 0 h0src)).truncation.terms.filter (0 ≤ ·)) w z‖ := by
          rw [transitionRemainderJet_weaken, hfib, ← hcut i 0 h0src, heq]
      _ ≤ Kc i * Real.exp (-Mb * (((fam.test q).geometry.determination sign j).scale j z).re) := hb
      _ ≤ Kρ * Real.exp (-Mb * (((fam.test q).geometry.determination sign j).scale j z).re) :=
        mul_le_mul_of_nonneg_right (hKle i).1 (Real.exp_pos _).le
  · -- the remainders over the fibers at the parent letters
    intro q i ν hν z hz w hw
    have hsrc := parentLetters_mem_sourcePrefixes hν
    have hzB := reg _ (rBd i) q hz
    exact (fiber_remainder_bound_cut hS hTc hTge hν ((Bd i).transition _ (htr _ hsrc)) (hcut i _ hsrc) q w
      (words w hw) hzB.1 hzB.2 (zeroAt i q _ hsrc z hzB)).trans
      (mul_le_mul_of_nonneg_right (hKle i).2 (Real.exp_pos _).le)
  · -- the growth of the parent letters
    intro q i ν hν z hz w hw
    have hx : (i, exponentCoordinates j.val ν) ∈ Xs :=
      Finset.mem_product.mpr ⟨Finset.mem_univ _, parentLetters_mem_sourcePrefixes hν⟩
    exact (hPG _ hx q z (reg _ rHp q hz) w (words w hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · -- the weighted next letters
    refine ⟨Mn, Hn, hMn, hHn, fun q i l hl z hz hr w hw => ?_⟩
    have hzB := reg _ (rBd i) q hz
    exact (hnext q i l hl z hzB hr w hw).trans
      (exp_rate_mono hMn (memberChildRate_le_loss H S sign j μ M N) (hXpos _ q z hzB))

/-! ## At every band -/

/-- **The members' non-owning data below the last band, from their growth, at any cuts.** As
`nonOwningMemberInputs_of_growth`, without asking the members' cuts to be canonical: the cleaned transitions at the zero
prefix are asked at the members' own cuts, and the canonical children which are demanded contain the cuts. -/
theorem nonOwningMemberInputs_of_growth_bounds (H : RegularOperation A B) {sign : Bool} {j : Fin m}
    (hj : j.val + 1 < m) {μ : Space j.val} {M : ℝ} {S : Finset ℝ} (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zeroAt : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        0 ∉ (A.core i).tree.children sign j ν → z ∈ (E i q).domain sign (PacketLabel.child j ν 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, memberBudget A ⟨sign, j, μ, M⟩⟩
        ((Bd i).transition _ (htr 0 (zero_mem_sourcePrefixes A sign j.castSucc μ))).truncation.terms Kc Hc)
    {L : PacketRequest m n k b} {Kg : ℝ} (G : ∀ i, PacketLabelGrowth fam (E i) L Kg) (hKg : 0 ≤ Kg)
    (wordsL : O.derivatives ⊆ L.derivatives) {Hd : RateThreshold m}
    (hHd : ∀ e ∈ Hd.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    (demand : ∀ i q, ∀ α ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms,
      ∀ z ∈ (fam.test q).admittedRegion Hd sign j .fringe,
        (fam.test q).MainDemandAt L sign (PacketLabel.child j α c) z)
    (side : ∀ q, 4 * Kg ≤ memberChildRate H S sign j μ M (R'.derivatives.sup List.length) *
      (fam.test q).geometry.sideWeight) :
    NonOwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j μ M S :=
  nonOwningMemberInputs_of_bounds fam E Bd h htay H hS htr words zeroAt cleaned fun i α hα =>
    weighted_children_of_growth fam (Bd i) (G i) hKg sign j hj α ((Bd i).transition _ (htr α hα)).truncation.terms
      (memberChildRate_pos H S sign j μ M _) wordsL hHd
      (fun q c hc z hz => demand i q α hα c
        (uniformTransition_terms_subset_source ((Bd i).transition _ (htr α hα)) hc) z hz) side

/-- **The members' non-owning data at the last band, at any cuts.** At the last band, for positive members, the members'
non-owning data hold where the zero children of the member prefixes are demanded on the owning fringe and the room of
the request fits the coefficients of the canonical children at every member prefix. -/
theorem nonOwningMemberInputs_last_bounds (H : RegularOperation A B) {sign : Bool} {j : Fin m}
    (hj : j.val + 1 = m) {μ : Space j.val} {M : ℝ} {S : Finset ℝ} (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (positive : ∀ i, (A.core i).tree.array.IsPositive)
    (zeroDemand : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        (fam.test q).MainDemandAt O sign (PacketLabel.child j ν 0) z)
    (fits : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms,
      ∀ hc : (PacketLabel.child j α c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient sign ((PacketLabel.child j α c).terminalExponent hc)).domain) :
    NonOwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j μ M S := by
  have h0src := zero_mem_sourcePrefixes A sign j.castSucc μ
  exact nonOwningMemberInputs_of_bounds fam E Bd h htay H hS htr words
    (nonOwningZero_of_demand fam E Bd sign j zeroDemand)
    (cleaned_last fam E Bd sign j hj (htr 0 h0src) positive fun i c hc _ =>
      fits i 0 h0src c (uniformTransition_terms_subset_source ((Bd i).transition _ (htr 0 h0src)) hc))
    fun i α hα => weighted_terminal_children_at (Bd i) sign j hj (htr α hα)
      (memberChildRate_pos H S sign j μ M (R'.derivatives.sup List.length))
      (fun c hc => fits i α hα c (uniformTransition_terms_subset_source ((Bd i).transition _ (htr α hα)) hc))

/-- **The members' non-owning data at every band, at any cuts.** As `nonOwningMemberInputs_of_growth_bounds` below the
last band and as `nonOwningMemberInputs_last_bounds` at the last band: the cleaned transitions at the members' cuts, the
growth, the demand of the canonical children and the side weights are read below the last band only, the positivity of
the members and the fit of the room to the coefficients of the canonical children at the last band only. -/
theorem nonOwningMemberInputs_at_band (H : RegularOperation A B) {sign : Bool} {j : Fin m} {μ : Space j.val}
    {M : ℝ} {S : Finset ℝ} (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zeroDemand : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        (fam.test q).MainDemandAt O sign (PacketLabel.child j ν 0) z)
    (cleaned : j.val + 1 < m → ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, memberBudget A ⟨sign, j, μ, M⟩⟩
        ((Bd i).transition _ (htr 0 (zero_mem_sourcePrefixes A sign j.castSucc μ))).truncation.terms Kc Hc)
    {L : PacketRequest m n k b} {Kg : ℝ} (G : ∀ i, PacketLabelGrowth fam (E i) L Kg) (hKg : 0 ≤ Kg)
    (wordsL : O.derivatives ⊆ L.derivatives) {Hd : RateThreshold m}
    (hHd : ∀ e ∈ Hd.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    (demand : j.val + 1 < m → ∀ i q, ∀ α ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms,
      ∀ z ∈ (fam.test q).admittedRegion Hd sign j .fringe,
        (fam.test q).MainDemandAt L sign (PacketLabel.child j α c) z)
    (side : j.val + 1 < m → ∀ q, 4 * Kg ≤ memberChildRate H S sign j μ M (R'.derivatives.sup List.length) *
      (fam.test q).geometry.sideWeight)
    (positive : j.val + 1 = m → ∀ i, (A.core i).tree.array.IsPositive)
    (fits : j.val + 1 = m → ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms,
      ∀ hc : (PacketLabel.child j α c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient sign ((PacketLabel.child j α c).terminalExponent hc)).domain) :
    NonOwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j μ M S := by
  rcases Nat.lt_or_ge (j.val + 1) m with hj | hj
  · exact nonOwningMemberInputs_of_growth_bounds fam E Bd h htay H hj hS htr words
      (nonOwningZero_of_demand fam E Bd sign j zeroDemand) (cleaned hj) G hKg wordsL hHd (demand hj) (side hj)
  · have hj' : j.val + 1 = m := by
      have := j.isLt
      omega
    exact nonOwningMemberInputs_last_bounds fam E Bd h htay H hj' hS htr words (positive hj') zeroDemand (fits hj')

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.uniformTransition_terms_subset_source
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.uniformTransition_mem_terms
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fiberTerms_subset_cut
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fiberTerms_zero_cut
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fiber_remainder_eq_cut
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fiber_remainder_bound_cut
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberCutTerms_of_mem
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberCutTerms_children
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberCutTerms_ge
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.letter_coverage_cut
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nextLetter_last_cases_cut
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.weighted_nextLetters_cut
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.zero_prefix_increment_words_gap
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nonOwningMemberInputs_of_bounds
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nonOwningMemberInputs_of_growth_bounds
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nonOwningMemberInputs_last_bounds
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nonOwningMemberInputs_at_band
