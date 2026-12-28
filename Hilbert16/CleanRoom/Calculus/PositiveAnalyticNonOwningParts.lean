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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetterCoverage
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowing
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeightedLetters
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.PrefixSupport
/-! # The members' non-owning data from their bounds

The members' data for the transition of a nonzero prefix (`PositiveAnalytic.NonOwningMemberInputs`) on a weakened
family, from the members' differentiated bounds at their transitions at every member prefix at the raised budget, cut
canonically. The coverage clauses are those of `PositiveAnalytic.letter_coverage`; the increment of the zero prefixes
along every word is `PositiveAnalytic.zero_prefix_increment_words`; the remainders over the fibers of the next letters
are the members' uniform transitions (`PositiveAnalytic.fiber_remainder_bound`) and, at the zero prefix, their cleaned
transitions; the parent letters grow at the growth margin (`PositiveAnalytic.parent_growth_at_margin`); the weighted
next letters are `PositiveAnalytic.weighted_nextLetters`. All of these read the members' weighted canonical children at
the member prefixes at one rate `PositiveAnalytic.memberChildRate`, fixed by the trees, the operation, the budget and
the length of the longest requested word: the least of half the gap of the positive zero-prefix children and the loss
rate of the transition. What remains to be given are the cleaned transitions at the zero prefix, the domain of the
absent zero child at the member prefixes and these weighted children
(`PositiveAnalytic.nonOwningMemberInputs_of_parts`).
Source: `03-separation.tex:132–147`; `04-calculus.tex:141–158,243–313,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ## Finitely many thresholds -/

/-- **One constant and one threshold for finitely many statements.** For statements which weaken with a larger constant
and with a threshold of more comparisons, a constant and a threshold in the given expressions for each of finitely many
indices give one constant and one threshold in them for all. -/
theorem exists_finite_common_bound {X : Type} (Xs : Finset X) (L : List (RateExpression m × ℝ))
    (P : X → ℝ → RateThreshold m → Prop)
    (monoM : ∀ x c c' Hw, c ≤ c' → P x c Hw → P x c' Hw)
    (monoH : ∀ x c (Hw Hw' : RateThreshold m), (∀ e ∈ Hw.comparisons, e ∈ Hw'.comparisons) → P x c Hw → P x c Hw')
    (each : ∀ x ∈ Xs, ∃ (c : ℝ) (Hw : RateThreshold m), 0 ≤ c ∧ (∀ e ∈ Hw.comparisons, ∃ t ∈ L, e.1 = t.1) ∧
      P x c Hw) :
    ∃ (c : ℝ) (Hw : RateThreshold m), 0 ≤ c ∧ (∀ e ∈ Hw.comparisons, ∃ t ∈ L, e.1 = t.1) ∧ ∀ x ∈ Xs, P x c Hw := by
  classical
  have each' : ∀ x : X, ∃ (c : ℝ) (Hw : RateThreshold m), 0 ≤ c ∧ (∀ e ∈ Hw.comparisons, ∃ t ∈ L, e.1 = t.1) ∧
      (x ∈ Xs → P x c Hw) := by
    intro x
    by_cases hx : x ∈ Xs
    · obtain ⟨c, Hw, h1, h2, h3⟩ := each x hx
      exact ⟨c, Hw, h1, h2, fun _ => h3⟩
    · exact ⟨0, ⟨[]⟩, le_rfl, fun e he => by simp at he, fun h => absurd h hx⟩
  choose c Hw hc hHw hP using each'
  refine ⟨∑ x ∈ Xs, c x, ⟨Xs.toList.flatMap fun x => (Hw x).comparisons⟩, Finset.sum_nonneg fun x _ => hc x, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp he
    exact hHw x e hx
  · intro x hx
    exact monoM x _ _ _ (Finset.single_le_sum (fun x _ => hc x) hx)
      (monoH x _ _ _ (fun e he => List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hx, he⟩) (hP x hx))

/-- A bound which loses a rate `ρ₁` of the exponent loses any larger rate, where the scale is nonnegative. -/
theorem exp_rate_mono {Mc c ρ₁ ρ₂ X : ℝ} (hMc : 0 ≤ Mc) (hρ : ρ₁ ≤ ρ₂) (hX : 0 ≤ X) :
    Mc * Real.exp (-(c - ρ₁) * X) ≤ Mc * Real.exp (-(c - ρ₂) * X) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMc
  nlinarith [mul_le_mul_of_nonneg_right hρ hX]

/-! ## The rate of the members' children -/

section Rate

variable {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- The gap of positive children depends on the truncations only through their terms. -/
theorem childrenGap_congr {sign : Bool} {j : Fin m} {Mb : ℝ}
    {t₁ t₂ : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb} (h : ∀ i, (t₁ i).terms = (t₂ i).terms) :
    childrenGap t₁ = childrenGap t₂ := by
  have key : ∀ {p q : ℝ → Prop}, p = q → ∀ (hp : ∃ x, p x) (hq : ∃ x, q x),
      Classical.choose hp = Classical.choose hq := by
    intro p q hpq hp hq
    subst hpq
    rfl
  unfold childrenGap
  refine key (funext fun cg => ?_) _ _
  simp only [h]

theorem nonowningLossRate_le_one (H : RegularOperation A B) (S : Finset ℝ) (sign : Bool)
    (j : Fin m) (μ : Space j.val) (M γg : ℝ) (r : ℕ) (y₀ : ComplexSpace s) (ρ gap : ℝ) :
    nonowningLossRate H S sign j μ M γg r y₀ ρ gap ≤ 1 := by
  unfold nonowningLossRate
  split_ifs
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · exact le_rfl

/-- The increment rate of a non-owning transition of the output: half the gap of the members' positive canonical
children at the zero prefix at the raised budget, at most one. -/
def memberZeroGap (A : PacketTuple C s) (sign : Bool) (j : Fin m) (μ : Space j.val) (M : ℝ) : ℝ :=
  min (childrenGap (fun i => sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, μ, M⟩)) / 2) 1

theorem memberZeroGap_pos (A : PacketTuple C s) (sign : Bool) (j : Fin m) (μ : Space j.val) (M : ℝ) :
    0 < memberZeroGap A sign j μ M :=
  lt_min (half_pos (childrenGap_spec _).1) one_pos

/-- **The rate of the members' children** at a non-owning transition of the output: the least of half the gap of the
members' positive canonical children at the zero prefix and the loss rate of the transition at the growth margin and
the increment rate, for words up to the length `N`. -/
def memberChildRate (H : RegularOperation A B) (S : Finset ℝ) (sign : Bool) (j : Fin m) (μ : Space j.val)
    (M : ℝ) (N : ℕ) : ℝ :=
  min (childrenGap (fun i => sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, μ, M⟩)) / 2)
    (nonowningLossRate H S sign j μ M (parentGrowthMargin A ⟨sign, j, μ, M⟩) N
      (ordinaryLimitTuple B (fun j => (b j : ℂ))) (admissionBall H) (memberZeroGap A sign j μ M))

theorem memberChildRate_pos (H : RegularOperation A B) (S : Finset ℝ) (sign : Bool) (j : Fin m)
    (μ : Space j.val) (M : ℝ) (N : ℕ) : 0 < memberChildRate H S sign j μ M N :=
  lt_min (half_pos (childrenGap_spec _).1) (nonowningLossRate_pos _ _ _ _ _ _ _ _ _ _ _)

theorem memberChildRate_le_gap (H : RegularOperation A B) (S : Finset ℝ) (sign : Bool) (j : Fin m)
    (μ : Space j.val) (M : ℝ) (N : ℕ) :
    memberChildRate H S sign j μ M N ≤
      childrenGap (fun i => sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, μ, M⟩)) / 2 :=
  min_le_left _ _

theorem memberChildRate_le_loss (H : RegularOperation A B) (S : Finset ℝ) (sign : Bool) (j : Fin m)
    (μ : Space j.val) (M : ℝ) (N : ℕ) :
    memberChildRate H S sign j μ M N ≤
      nonowningLossRate H S sign j μ M (parentGrowthMargin A ⟨sign, j, μ, M⟩) N
        (ordinaryLimitTuple B (fun j => (b j : ℂ))) (admissionBall H) (memberZeroGap A sign j μ M) :=
  min_le_right _ _

theorem memberChildRate_le_one (H : RegularOperation A B) (S : Finset ℝ) (sign : Bool) (j : Fin m)
    (μ : Space j.val) (M : ℝ) (N : ℕ) : memberChildRate H S sign j μ M N ≤ 1 :=
  (memberChildRate_le_loss H S sign j μ M N).trans (nonowningLossRate_le_one _ _ _ _ _ _ _ _ _ _ _)

end Rate

/-! ## The assembly -/

variable {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R' : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι) (h : R'.Refines O)
  (htay : R'.taylorOrder = O.taylorOrder) (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q))
  (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

/-- **The members' non-owning data from their bounds.** On the weakening of a family on which every member has
differentiated bounds at its transitions `⟨sign, j, ν, memberBudget⟩` at every member prefix `ν` of a transition of the
output at the prefix `μ` and budget `M`, cut canonically, with the retained children `S` of the output below
`max 0 M + 1` and every word up to the weakened request's longest: the members' non-owning data at `μ`, `M` and `S`
hold, given the members' cleaned transitions at the zero prefix, the domain of the absent zero child at the member
prefixes on the fringe and the members' weighted canonical children at every member prefix losing at most the rate
`memberChildRate` of their exponents. -/
theorem nonOwningMemberInputs_of_parts (H : RegularOperation A B) {sign : Bool} {j : Fin m} {μ : Space j.val}
    {M : ℝ} {S : Finset ℝ} (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (hcanon : ∀ i ν (hν : ν ∈ sourcePrefixes A sign j.castSucc μ),
      ((Bd i).transition _ (htr ν hν)).truncation.terms =
        (sourcePrefixTruncation (A.core i).tree sign j ν (memberBudget A ⟨sign, j, μ, M⟩)).terms)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zeroAt : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        0 ∉ (A.core i).tree.children sign j ν → z ∈ (E i q).domain sign (PacketLabel.child j ν 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, memberBudget A ⟨sign, j, μ, M⟩⟩
        (sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, μ, M⟩)).terms Kc Hc)
    (weighted : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ, ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms,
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
  have hXpos : ∀ (H₀ : RateThreshold m) q, ∀ z ∈ (fam.test q).admittedRegion H₀ sign j .fringe,
      0 ≤ (((fam.test q).geometry.determination sign j).scale j z).re := fun H₀ q z hz =>
    (scale_re_pos_of_room (fam.test q).geometry (le_refl j)
      ((fam.test q).admittedRegion_subset_domain H₀ sign j .fringe hz)).le
  let Xs : Finset (Fin s × Space j.val) := (Finset.univ : Finset (Fin s)) ×ˢ sourcePrefixes A sign j.castSucc μ
  -- the weighted canonical children of all members at all member prefixes
  obtain ⟨Mw, Hw, hMw, hHw, hW⟩ := exists_finite_common_bound Xs fam.threshold.comparisons
    (fun x c Hw => ∀ q, ∀ c' ∈ (sourcePrefixTruncation (A.core x.1).tree sign j x.2 Mb).terms,
      ∀ z ∈ (fam.test q).admittedRegion (Bd x.1).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
      ∀ w ∈ O.derivatives,
        ‖((wordSplits w).map fun qp => transitionWeightJet (E x.1 q) sign j c' qp.1 z *
          ((E x.1 q).raw sign (PacketLabel.child j x.2 c')).jet qp.2 z).sum‖ ≤
            c * Real.exp (-(c' - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re))
    (fun x c c' Hw hcc' hP q c'' hc'' z hz hr w hw =>
      (hP q c'' hc'' z hz hr w hw).trans (mul_le_mul_of_nonneg_right hcc' (Real.exp_pos _).le))
    (fun x c Hw Hw' sub hP q c'' hc'' z hz hr w hw => hP q c'' hc'' z hz (fun e he => hr e (sub e he)) w hw)
    (fun x hx => weighted x.1 x.2 (Finset.mem_product.mp hx).2)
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
          hW x hx q c (by rw [← hcanon x.1 x.2 hα]; exact hc) z hz hr w hw⟩
      exact ⟨Mg, Hq, zero_le_one.trans hMg, hHq, hb⟩)
  -- the cleaned transitions and the increment at the zero prefix
  choose Kc Hc hKc hHc hcl using cleaned
  have cleaned' : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, Mb⟩ ((Bd i).transition _ (htr 0 h0src)).truncation.terms Kc Hc :=
    fun i => ⟨Kc i, Hc i, hKc i, hHc i, by rw [hcanon i 0 h0src]; exact hcl i⟩
  have hgap : childrenGap (fun i => ((Bd i).transition _ (htr 0 h0src)).truncation) =
      childrenGap (fun i => sourcePrefixTruncation (A.core i).tree sign j 0 Mb) :=
    childrenGap_congr (fun i => hcanon i 0 h0src)
  obtain ⟨Hi, Cinc, _, hHi, hinc⟩ := zero_prefix_increment_words fam E Bd sign j (one_le_memberBudget _)
    (htr 0 h0src) words (fun i q z hz h0 => zeroAt i q 0 h0src z hz h0) cleaned'
    ⟨Mw, Hw, hMw, hHw, fun q i c hc z hz hr w hw => by
      have hc' : c ∈ (sourcePrefixTruncation (A.core i).tree sign j 0 Mb).terms := by
        rw [← hcanon i 0 h0src]
        exact (Finset.mem_filter.mp hc).1
      refine (hW (i, 0) (Finset.mem_product.mpr ⟨Finset.mem_univ _, h0src⟩) q c hc' z hz hr w (words w hw)).trans
        (exp_rate_mono hMw ?_ (hXpos _ q z hz))
      rw [hgap]
      exact memberChildRate_le_gap H S sign j μ M N⟩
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
  have cov := letter_coverage fam E Bd hS htr hcanon zeroAt rBd
  -- the constants
  set Kρ : ℝ := ∑ i, (Kc i + (Bd i).constant)
  have hKle : ∀ i, Kc i ≤ Kρ ∧ (Bd i).constant ≤ Kρ := fun i => by
    have hsum : Kc i + (Bd i).constant ≤ Kρ := Finset.single_le_sum (f := fun i => Kc i + (Bd i).constant)
      (fun i _ => add_nonneg (hKc i) (Bd i).constant_positive.le) (Finset.mem_univ i)
    have h1 := hKc i
    have h2 := (Bd i).constant_positive.le
    exact ⟨by linarith, by linarith⟩
  have hKρ0 : 0 ≤ Kρ := Finset.sum_nonneg fun i _ => add_nonneg (hKc i) (Bd i).constant_positive.le
  obtain ⟨Mn, Hn, hMn, hHn, hnext⟩ := weighted_nextLetters fam E Bd hS N words zeroAt weighted
  refine ⟨Hth, memberTermsAt A sign j μ M, memberZeroTerms A sign j μ M, Cinc, memberZeroGap A sign j μ M, Kρ,
    max 1 Mg₀, parentGrowthMargin A ⟨sign, j, μ, M⟩, Mb, ?_,
    fun i ν c hc => memberTermsAt_children i ν hc, fun i c hc => memberZeroTerms_children i hc,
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
    have hb := hinc q i z (reg _ rHi q hz) w hw
    rw [hgap] at hb
    exact hb
  · -- the remainder at the zero prefix
    intro q i z hz w hw
    have hzB := reg _ (rBd i) q hz
    have hfib := fiberTerms_zero (A := A) (sign := sign) (j := j) (μ := μ) hS i
    have heq := transitionRemainderJet_insert_zero (E i q) (⟨sign, j, 0, Mb⟩ : TransitionRequest m)
      (sourcePrefixTruncation (A.core i).tree sign j 0 Mb) hMb0 w (fun hn => zeroAt i q 0 h0src z hzB hn)
    have hb := hcl i q z (reg _ (rHc i) q hz) w (words w hw)
    calc ‖transitionRemainderJet ((E i q).weaken h) ⟨sign, j, 0, Mb⟩
          (insert 0 (fiberTerms (nextLetters A sign j μ S (memberTermsAt A sign j μ M) (memberZeroTerms A sign j μ M) i)
            0)) w z‖
        = ‖transitionRemainderJet (E i q) ⟨sign, j, 0, Mb⟩
            ((sourcePrefixTruncation (A.core i).tree sign j 0 Mb).terms.filter (0 ≤ ·)) w z‖ := by
          rw [transitionRemainderJet_weaken, hfib, ← heq]
          rfl
      _ ≤ Kc i * Real.exp (-Mb * (((fam.test q).geometry.determination sign j).scale j z).re) := hb
      _ ≤ Kρ * Real.exp (-Mb * (((fam.test q).geometry.determination sign j).scale j z).re) :=
        mul_le_mul_of_nonneg_right (hKle i).1 (Real.exp_pos _).le
  · -- the remainders over the fibers at the parent letters
    intro q i ν hν z hz w hw
    have hsrc := parentLetters_mem_sourcePrefixes hν
    have hzB := reg _ (rBd i) q hz
    exact (fiber_remainder_bound hS hν ((Bd i).transition _ (htr _ hsrc)) (hcanon i _ hsrc) q w (words w hw)
      hzB.1 hzB.2 (zeroAt i q _ hsrc z hzB)).trans (mul_le_mul_of_nonneg_right (hKle i).2 (Real.exp_pos _).le)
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

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_finite_common_bound
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exp_rate_mono
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.childrenGap_congr
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nonowningLossRate_le_one
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberZeroGap_pos
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberChildRate_pos
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberChildRate_le_one
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nonOwningMemberInputs_of_parts
