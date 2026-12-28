import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticExponents
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFiberTerms
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticIncrement
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.Retest.PrefixSupport
/-! # The coverage of the zero prefixes and of the letters

Take a transition of the output at a prefix `μ` with budget `M`, its retained children below `max 0 M + 1`, and members
with differentiated bounds at their transitions at every member prefix of `μ` at the raised budget, cut canonically.
Where a member's transition is evaluated, its parent and its retained children are (`transition_paid_domains`). The
zero prefix and every parent letter are parents of such transitions, and every next letter is a retained child of one,
or its absent zero child (`PositiveAnalytic.fiberTerms_subset_insert_zero`, `PositiveAnalytic.fiberTerms_zero`). So the
admitted owning fringe lies in the domains of the zero prefixes, of the parent letters and of the next letters, given
the domain of the absent zero child at the member prefixes (`PositiveAnalytic.letter_coverage`).
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:141–158,243–306`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

/-- The next letter's label is the child label of its last exponent over its prefix. -/
theorem nextLetter_label {j : Fin m} (l : Retest.FlagExponent (j.val + 1)) :
    (⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) l⟩ : PacketLabel m) =
      PacketLabel.child j (exponentCoordinates j.val (prefixProjection j.val l)) (lastExponent j.val l) := by
  rw [child_label_eq, ← eq_childExponent]

/-- **The paid domains at a member prefix.** Where a member's canonically cut transition at a member prefix is
evaluated, its parent and its canonical children are. -/
theorem member_paid {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ}
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (hcanon : ∀ i ν (hν : ν ∈ sourcePrefixes A sign j.castSucc μ),
      ((Bd i).transition _ (htr ν hν)).truncation.terms =
        (sourcePrefixTruncation (A.core i).tree sign j ν (memberBudget A ⟨sign, j, μ, M⟩)).terms)
    {ν : Space j.val} (hν : ν ∈ sourcePrefixes A sign j.castSucc μ) (q : ι) (i : Fin s) {z : ℂ}
    (hz : z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe) :
    z ∈ (E i q).domain sign ⟨j.castSucc, ν⟩ ∧
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j ν (memberBudget A ⟨sign, j, μ, M⟩)).terms,
        z ∈ (E i q).domain sign (PacketLabel.child j ν c) := by
  have paid := transition_paid_domains (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m)
    ((Bd i).transition _ (htr ν hν)).truncation.terms (((Bd i).transition _ (htr ν hν)).evaluation q) hz
  refine ⟨paid.1, fun c hc => paid.2 c ?_⟩
  rw [hcanon i ν hν]
  exact hc

/-- **The coverage of the zero prefixes and of the letters.** With the retained children of the output below
`max 0 M + 1`, the members' transitions at every member prefix at the raised budget among the family's, cut canonically,
and the domain of the absent zero child at every member prefix, the admitted owning fringe past a threshold which
readies the members' bounds lies in the domains of every member's zero prefix, next zero prefix, parent letters and next
letters. -/
theorem letter_coverage {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {S : Finset ℝ}
    (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (hcanon : ∀ i ν (hν : ν ∈ sourcePrefixes A sign j.castSucc μ),
      ((Bd i).transition _ (htr ν hν)).truncation.terms =
        (sourcePrefixTruncation (A.core i).tree sign j ν (memberBudget A ⟨sign, j, μ, M⟩)).terms)
    (zeroAt : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        0 ∉ (A.core i).tree.children sign j ν → z ∈ (E i q).domain sign (PacketLabel.child j ν 0))
    {H : RateThreshold m} (hH : ∀ i (P : FreePath F) u, H.Ready P u → (Bd i).threshold.Ready P u) :
    (∀ q i, (fam.test q).admittedRegion H sign j .fringe ⊆ (E i q).domain sign ⟨j.castSucc, 0⟩) ∧
    (∀ q i, (fam.test q).admittedRegion H sign j .fringe ⊆ (E i q).domain sign ⟨⟨j.val + 1, by omega⟩, 0⟩) ∧
    (∀ q i, ∀ ν ∈ parentLetters A sign j μ S i, (fam.test q).admittedRegion H sign j .fringe ⊆
      (E i q).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩) ∧
    (∀ q i, ∀ l ∈ nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i,
      (fam.test q).admittedRegion H sign j .fringe ⊆
        (E i q).domain sign ⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) l⟩) := by
  classical
  have reg : ∀ q i, ∀ z ∈ (fam.test q).admittedRegion H sign j .fringe,
      z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe :=
    fun q i z hz => ⟨hz.1, hz.2.1, hH i _ _ hz.2.2⟩
  have h0src := zero_mem_sourcePrefixes A sign j.castSucc μ
  have hpos : (0 : ℝ) < memberBudget A ⟨sign, j, μ, M⟩ := zero_lt_one.trans_le (one_le_memberBudget _)
  -- the zero child of a member prefix
  have zeroChild : ∀ q i, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion H sign j .fringe, z ∈ (E i q).domain sign (PacketLabel.child j ν 0) := by
    intro q i ν hν z hz
    by_cases h0 : (0 : ℝ) ∈ (A.core i).tree.children sign j ν
    · refine (member_paid fam E Bd htr hcanon hν q i (reg q i z hz)).2 0
        (((sourcePrefixTruncation (A.core i).tree sign j ν _).exact_terms 0).mpr ⟨h0, ?_⟩)
      show (0 : ℝ) < max 0 (memberBudget A ⟨sign, j, μ, M⟩) + 1
      exact hpos.trans_le ((le_max_right 0 _).trans (le_add_of_nonneg_right zero_le_one))
    · exact zeroAt i q ν hν z (reg q i z hz) h0
  refine ⟨fun q i z hz => (member_paid fam E Bd htr hcanon h0src q i (reg q i z hz)).1, ?_, ?_, ?_⟩
  · intro q i z hz
    rw [← child_zero_zero j]
    exact zeroChild q i 0 h0src z hz
  · intro q i ν hν z hz
    exact (member_paid fam E Bd htr hcanon (parentLetters_mem_sourcePrefixes hν) q i (reg q i z hz)).1
  · intro q i l hl z hz
    rw [nextLetter_label l]
    have hfib : lastExponent j.val l ∈
        fiberTerms (nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i)
          (prefixProjection j.val l) := by
      unfold fiberTerms
      exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, rfl⟩, rfl⟩
    by_cases hz0 : prefixProjection j.val l = 0
    · rw [hz0] at hfib
      rw [fiberTerms_zero hS i] at hfib
      have hc := (Finset.mem_filter.mp hfib).1
      have hcoord : exponentCoordinates j.val (prefixProjection j.val l) = 0 := by
        rw [hz0, exponentCoordinates_zero_eq]
      rw [hcoord]
      exact (member_paid fam E Bd htr hcanon h0src q i (reg q i z hz)).2 _ hc
    · have hpar := nextLetters_prefix hl hz0
      have hsrc := parentLetters_mem_sourcePrefixes hpar
      rcases Finset.mem_insert.mp (fiberTerms_subset_insert_zero hS hpar hfib) with h | h
      · rw [h]
        exact zeroChild q i _ hsrc z hz
      · exact (member_paid fam E Bd htr hcanon hsrc q i (reg q i z hz)).2 _ h

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nextLetter_label
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.member_paid
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.letter_coverage
