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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedRemainder
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticExponents
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFiberTerms
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetterCoverage
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.PrefixSupport
/-! # The weighted next letters

A weighted next letter of a member is the weighted child of its last exponent over its prefix
(`PositiveAnalytic.nextLetter_label`). That exponent is a canonical term of the member's transition at its prefix, a
member prefix, or the absent zero child there, whose weighted child vanishes where it is evaluated. So where every
member's weighted canonical children at every member prefix lose at most a rate `ρ` of their exponents, the weighted
next letters lose at most `ρ` of their last exponents, past one threshold of the family
(`PositiveAnalytic.weighted_nextLetters`).
Source: `04-calculus.tex:141–158,243–306,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

/-- The prefix of a next letter is a member prefix. -/
theorem nextLetter_prefix_mem {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {S : Finset ℝ} {i : Fin s}
    {l : Retest.FlagExponent (j.val + 1)}
    (hl : l ∈ nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i) :
    exponentCoordinates j.val (prefixProjection j.val l) ∈ sourcePrefixes A sign j.castSucc μ := by
  by_cases hz0 : prefixProjection j.val l = 0
  · rw [hz0, exponentCoordinates_zero_eq]
    exact zero_mem_sourcePrefixes A sign j.castSucc μ
  · exact parentLetters_mem_sourcePrefixes (nextLetters_prefix hl hz0)

/-- The last exponent of a next letter is a canonical term at its prefix, or the absent zero child there. -/
theorem nextLetter_last_cases {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {S : Finset ℝ}
    (hS : ∀ c ∈ S, c < max 0 M + 1) {i : Fin s} {l : Retest.FlagExponent (j.val + 1)}
    (hl : l ∈ nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i) :
    lastExponent j.val l ∈ (sourcePrefixTruncation (A.core i).tree sign j
        (exponentCoordinates j.val (prefixProjection j.val l)) (memberBudget A ⟨sign, j, μ, M⟩)).terms ∨
      (lastExponent j.val l = 0 ∧
        (0 : ℝ) ∉ (A.core i).tree.children sign j (exponentCoordinates j.val (prefixProjection j.val l))) := by
  classical
  have hfib : lastExponent j.val l ∈
      fiberTerms (nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i)
        (prefixProjection j.val l) := by
    unfold fiberTerms
    exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, rfl⟩, rfl⟩
  by_cases hz0 : prefixProjection j.val l = 0
  · rw [hz0] at hfib
    rw [fiberTerms_zero hS i] at hfib
    left
    rw [hz0, exponentCoordinates_zero_eq]
    exact (Finset.mem_filter.mp hfib).1
  · rcases Finset.mem_insert.mp (fiberTerms_subset_insert_zero hS (nextLetters_prefix hl hz0) hfib) with h | h
    · by_cases hch : (0 : ℝ) ∈ (A.core i).tree.children sign j (exponentCoordinates j.val (prefixProjection j.val l))
      · left
        rw [h]
        exact mem_memberTermsAt hch (zero_lt_one.trans_le (one_le_memberBudget _))
      · exact Or.inr ⟨h, hch⟩
    · exact Or.inl h

/-- **The weighted next letters.** With the retained children of the output below `max 0 M + 1`, every word up to `N`
asked by the family, the domain of the absent zero child at every member prefix, and every member's weighted canonical
children at every member prefix at the raised budget losing at most a rate `ρ` of their exponents past a threshold of the
family: every member's weighted next letters lose at most `ρ` of their last exponents past one threshold of the family,
along every word up to `N`. -/
theorem weighted_nextLetters {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ} {S : Finset ℝ}
    (hS : ∀ c ∈ S, c < max 0 M + 1) {ρ : ℝ} (N : ℕ)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ O.derivatives)
    (zeroAt : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        0 ∉ (A.core i).tree.children sign j ν → z ∈ (E i q).domain sign (PacketLabel.child j ν 0))
    (each : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ, ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms,
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w ∈ O.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re)) :
    ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ l ∈ nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i,
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          ‖weightedJet (E i q) sign j l w z‖ ≤
            Mc * Real.exp (-(lastExponent j.val l - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re) := by
  classical
  have each' : ∀ x : Fin s × Space j.val, ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      (x.2 ∈ sourcePrefixes A sign j.castSucc μ → ∀ q,
        ∀ c ∈ (sourcePrefixTruncation (A.core x.1).tree sign j x.2 (memberBudget A ⟨sign, j, μ, M⟩)).terms,
        ∀ z ∈ (fam.test q).admittedRegion (Bd x.1).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w ∈ O.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E x.1 q) sign j c qp.1 z *
            ((E x.1 q).raw sign (PacketLabel.child j x.2 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re)) := by
    intro x
    by_cases hx : x.2 ∈ sourcePrefixes A sign j.castSucc μ
    · obtain ⟨Mc, Hw, h1, h2, h3⟩ := each x.1 x.2 hx
      exact ⟨Mc, Hw, h1, h2, fun _ => h3⟩
    · exact ⟨0, ⟨[]⟩, le_rfl, fun e he => by simp at he, fun h => absurd h hx⟩
  choose Mc Hw hMc hHw hw using each'
  let X : Finset (Fin s × Space j.val) := (Finset.univ : Finset (Fin s)) ×ˢ sourcePrefixes A sign j.castSucc μ
  refine ⟨∑ x ∈ X, Mc x, ⟨X.toList.flatMap fun x => (Hw x).comparisons⟩, Finset.sum_nonneg fun x _ => hMc x, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp he
    exact hHw x e hx
  intro q i l hl z hz hr w hwl
  have hαsrc := nextLetter_prefix_mem hl
  have hmem : (i, exponentCoordinates j.val (prefixProjection j.val l)) ∈ X :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, hαsrc⟩
  have rI : (Hw (i, exponentCoordinates j.val (prefixProjection j.val l))).Ready (fam.test q).path z.re :=
    fun e he => hr e (List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr hmem, he⟩)
  have hle : Mc (i, exponentCoordinates j.val (prefixProjection j.val l)) ≤ ∑ x ∈ X, Mc x :=
    Finset.single_le_sum (fun x _ => hMc x) hmem
  have hjet : weightedJet (E i q) sign j l w z =
      ((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j (lastExponent j.val l) qp.1 z *
        ((E i q).raw sign (PacketLabel.child j (exponentCoordinates j.val (prefixProjection j.val l))
          (lastExponent j.val l))).jet qp.2 z).sum := by
    unfold weightedJet
    rw [nextLetter_label l]
  rw [hjet]
  rcases nextLetter_last_cases hS hl with hc | ⟨h0, habs⟩
  · exact (hw (i, _) hαsrc q _ hc z hz rI w (words w hwl)).trans
      (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
  · have hdom := zeroAt i q _ hαsrc z hz habs
    rw [h0]
    have hpt : ∀ qp : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)),
        transitionWeightJet (E i q) sign j 0 qp.1 z *
          ((E i q).raw sign (PacketLabel.child j (exponentCoordinates j.val (prefixProjection j.val l)) 0)).jet
            qp.2 z = 0 := fun qp => by
      rw [absent_child_jet (E i q) habs qp.2 hdom, mul_zero]
    simp only [hpt, List.map_const', List.sum_replicate, smul_zero, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun x _ => hMc x) (Real.exp_pos _).le

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nextLetter_prefix_mem
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nextLetter_last_cases
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.weighted_nextLetters
