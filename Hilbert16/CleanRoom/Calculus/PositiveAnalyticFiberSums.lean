import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticExponents
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSplitBounds
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.PrefixSupport
/-! # Fiber sums of weighted next letters

The weighted next letters over a projected letter are the member's weighted children at that
letter, so the member's transition remainder over the fiber is its parent minus their sum. At
the zero prefix the zero child carries weight one. The split constant of a growing parent bound
is controlled by its power of the growth.
Source: `04-calculus.tex:245–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Finset Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq} {C' : PacketCore Tag F n b}

theorem coordinates_of_prefix {j : ℕ} {l : Retest.FlagExponent (j + 1)}
    {ν : Retest.FlagExponent j} (hl : prefixProjection j l = ν) :
    exponentCoordinates (j + 1) l = Fin.snoc (exponentCoordinates j ν) (lastExponent j l) := by
  conv_lhs => rw [eq_childExponent j l]
  rw [childExponent_coordinates, hl]

/-- The weighted next letters over a projected letter are the weighted children there. -/
theorem sum_weightedJet_fiber (E : PacketEvaluation C' T) (sign : Bool) (j : Fin m)
    (L' : Finset (Retest.FlagExponent (j.val + 1))) (ν : Retest.FlagExponent j.val)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ∑ l ∈ L'.filter (fun l => prefixProjection j.val l = ν), weightedJet E sign j l w z =
      ∑ c ∈ fiberTerms L' ν, ((wordSplits w).map fun qp =>
        transitionWeightJet E sign j c qp.1 z *
          (E.raw sign (PacketLabel.child j (exponentCoordinates j.val ν) c)).jet qp.2 z).sum := by
  classical
  unfold fiberTerms
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro l hl
    have hcoord := coordinates_of_prefix (Finset.mem_filter.mp hl).2
    unfold weightedJet
    rw [hcoord]
    rfl
  · intro l₁ h₁ l₂ h₂ heq
    exact eq_of_prefix_last
      ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq

/-- A member's transition remainder over a fiber is its parent minus the weighted next letters. -/
theorem transitionRemainderJet_fiber (E : PacketEvaluation C' T) (sign : Bool) (j : Fin m)
    (L' : Finset (Retest.FlagExponent (j.val + 1))) (ν : Retest.FlagExponent j.val) (budget : ℝ)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    transitionRemainderJet E ⟨sign, j, exponentCoordinates j.val ν, budget⟩ (fiberTerms L' ν) w z =
      (E.raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z -
        ∑ l ∈ L'.filter (fun l => prefixProjection j.val l = ν), weightedJet E sign j l w z := by
  rw [sum_weightedJet_fiber]
  rfl

theorem zero_not_mem_fiberTerms {j : ℕ} {L' : Finset (Retest.FlagExponent (j + 1))}
    (hpos : ∀ l ∈ L', 0 < l) : (0 : ℝ) ∉ fiberTerms L' 0 := by
  classical
  intro h
  unfold fiberTerms at h
  obtain ⟨l, hl, hl0⟩ := Finset.mem_image.mp h
  obtain ⟨hlL, hlπ⟩ := Finset.mem_filter.mp hl
  have hl0' : l = 0 :=
    eq_of_prefix_last (hlπ.trans (map_zero (prefixProjection j)).symm)
      (hl0.trans (map_zero (lastExponent j)).symm)
  have h1 := hpos l hlL
  rw [hl0'] at h1
  exact lt_irrefl _ h1

theorem transitionRemainderJet_insert (E : PacketEvaluation C' T) (sign : Bool) (j : Fin m)
    (α : Space j.val) (budget : ℝ) {terms : Finset ℝ} {c : ℝ} (hc : c ∉ terms)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    transitionRemainderJet E ⟨sign, j, α, budget⟩ (insert c terms) w z =
      transitionRemainderJet E ⟨sign, j, α, budget⟩ terms w z -
        ((wordSplits w).map fun qp => transitionWeightJet E sign j c qp.1 z *
          (E.raw sign (PacketLabel.child j α c)).jet qp.2 z).sum := by
  classical
  simp only [transitionRemainderJet, Finset.sum_insert hc]
  ring

/-- At the zero prefix the member's transition remainder over the zero child and the fiber is
the increment of its zero prefixes minus the weighted next letters with zero prefix. -/
theorem transitionRemainderJet_zero_fiber (E : PacketEvaluation C' T) (sign : Bool) (j : Fin m)
    (L' : Finset (Retest.FlagExponent (j.val + 1))) (hpos : ∀ l ∈ L', 0 < l) (budget : ℝ)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    transitionRemainderJet E ⟨sign, j, 0, budget⟩ (insert 0 (fiberTerms L' 0)) w z =
      (E.raw sign ⟨j.castSucc, 0⟩).jet w z - (E.raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z -
        ∑ l ∈ L'.filter (fun l => prefixProjection j.val l = 0), weightedJet E sign j l w z := by
  classical
  have h := transitionRemainderJet_fiber E sign j L' 0 budget w z
  rw [exponentCoordinates_zero_eq] at h
  rw [transitionRemainderJet_insert E sign j 0 budget (zero_not_mem_fiberTerms hpos), h,
    wordSplits_transitionWeightJet_zero E sign j w z
      (fun u => (E.raw sign (PacketLabel.child j 0 0)).jet u z), zero_child_label]
  ring

/-- The split constant at a parent bound below a multiple of a growth factor is at most the
split constant at that multiple times the power of the growth factor. -/
theorem splitConstant_le_scale (s r K₀ : ℕ) {ℓ A E M : ℝ} (hℓ : 0 ≤ ℓ) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hE : 1 ≤ E) (hME : M ≤ A * E) :
    splitConstant s r K₀ ℓ M ≤ splitConstant s r K₀ ℓ A * E ^ K₀ := by
  unfold splitConstant
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ K₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h2 : (0 : ℝ) ≤ 2 ^ r := by positivity
  have hpow : ((2 : ℝ) ^ r * M) ^ k ≤ ((2 : ℝ) ^ r * A) ^ k * E ^ K₀ := by
    calc ((2 : ℝ) ^ r * M) ^ k ≤ ((2 : ℝ) ^ r * A * E) ^ k := by
          apply pow_le_pow_left₀ (mul_nonneg h2 hM)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hME h2
      _ = ((2 : ℝ) ^ r * A) ^ k * E ^ k := mul_pow _ _ _
      _ ≤ ((2 : ℝ) ^ r * A) ^ k * E ^ K₀ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE hk') (pow_nonneg (mul_nonneg h2 hA) k)
  have hs : (0 : ℝ) ≤ (s : ℝ) ^ k := by positivity
  have hℓk : (0 : ℝ) ≤ ℓ ^ k := pow_nonneg hℓ k
  have h1k : (0 : ℝ) ≤ 1 + k := by positivity
  calc (s : ℝ) ^ k * ((2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (1 + k))
      ≤ (s : ℝ) ^ k * ((2 : ℝ) ^ r * (ℓ ^ k * (((2 : ℝ) ^ r * A) ^ k * E ^ K₀)) * (1 + k)) := by
        apply mul_le_mul_of_nonneg_left _ hs
        apply mul_le_mul_of_nonneg_right _ h1k
        apply mul_le_mul_of_nonneg_left _ h2
        exact mul_le_mul_of_nonneg_left hpow hℓk
    _ = (s : ℝ) ^ k * ((2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * A) ^ k) * (1 + k)) * E ^ K₀ := by
        ring

#print axioms transitionRemainderJet_fiber
#print axioms transitionRemainderJet_zero_fiber
#print axioms splitConstant_le_scale

end Hilbert16.CleanRoom.PositiveAnalytic
