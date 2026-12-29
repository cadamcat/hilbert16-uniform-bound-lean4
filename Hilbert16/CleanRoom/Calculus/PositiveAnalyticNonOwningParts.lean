import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticIncrement
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetterCoverage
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

end Hilbert16.CleanRoom.PositiveAnalytic
