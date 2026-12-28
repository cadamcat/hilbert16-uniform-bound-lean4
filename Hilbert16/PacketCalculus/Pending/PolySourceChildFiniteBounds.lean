import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Finite coefficients and child counts for recursive source transitions -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:280–309.
Enumerate R.transitions, each actual polyTransitionSources list, its finite
source truncation and R.derivatives. Sum the absolute values of the weight
factors and all child counts, adding one. Each requested factor and count
is a term of that finite nonnegative sum. Repeated source occurrences are
retained; no choice of input truncation enters this envelope.
-/
/-- One constant bounds all actual source-child coefficients and counts,
before tests or input truncations are chosen.
Source: 04-calculus.tex:280–309. -/
theorem polySourceChild_finite_bounds (A : PacketTuple C s)
    (p : PacketPolynomial s) (R : PacketRequest m n k b) (B K : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (t : TransitionRequest m), t ∈ R.transitions →
        ∀ (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ),
          (q, α, M) ∈ polyTransitionSources A t.sign p t.band
            t.prefixValues t.budget →
          ((sourcePrefixTruncation (polyRawFamily A q).tree
            t.sign t.band α M).terms.card : ℝ) ≤ D ∧
          ∀ a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree
              t.sign t.band α M).terms,
            ∀ word ∈ R.derivatives,
              polySourceChildWeightFactor F t.band a B K word ≤ D := by
  classical
  let Fb : (t : TransitionRequest m) → PacketPolynomial s × Space t.band.val × ℝ → ℝ :=
    fun t x =>
      ((sourcePrefixTruncation (polyRawFamily A x.1).tree t.sign t.band
          x.2.1 x.2.2).terms.card : ℝ) +
        ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A x.1).tree t.sign t.band
            x.2.1 x.2.2).terms,
          ∑ word ∈ R.derivatives,
            |polySourceChildWeightFactor F t.band a B K word|
  let Gb : TransitionRequest m → ℝ := fun t =>
    ∑ x ∈ (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset,
      Fb t x
  have hFnn : ∀ (t : TransitionRequest m)
      (x : PacketPolynomial s × Space t.band.val × ℝ), 0 ≤ Fb t x := by
    intro t x
    exact add_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun w _ => abs_nonneg _)
  have hGnn : ∀ t : TransitionRequest m, 0 ≤ Gb t := by
    intro t
    exact Finset.sum_nonneg fun x _ => hFnn t x
  refine ⟨1 + ∑ t ∈ R.transitions.toFinset, Gb t,
    le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => hGnn t), ?_⟩
  intro t ht q α M hq
  have htT : t ∈ R.transitions.toFinset := List.mem_toFinset.mpr ht
  have hxT : (q, α, M) ∈
      (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset :=
    List.mem_toFinset.mpr hq
  have hGle : Gb t ≤ ∑ u ∈ R.transitions.toFinset, Gb u :=
    Finset.single_le_sum (fun u _ => hGnn u) htT
  have hFle : Fb t (q, α, M) ≤ Gb t :=
    Finset.single_le_sum (fun x _ => hFnn t x) hxT
  have hDle : Fb t (q, α, M) ≤ 1 + ∑ u ∈ R.transitions.toFinset, Gb u :=
    hFle.trans (le_trans hGle (le_add_of_nonneg_left zero_le_one))
  constructor
  · have hcard : ((sourcePrefixTruncation (polyRawFamily A q).tree t.sign
        t.band α M).terms.card : ℝ) ≤ Fb t (q, α, M) :=
      le_add_of_nonneg_right
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun w _ => abs_nonneg _)
    linarith
  · intro a ha word hw
    have hword : |polySourceChildWeightFactor F t.band a B K word| ≤
        ∑ word' ∈ R.derivatives,
          |polySourceChildWeightFactor F t.band a B K word'| :=
      Finset.single_le_sum
        (f := fun word' => |polySourceChildWeightFactor F t.band a B K word'|)
        (fun w' _ => abs_nonneg _) hw
    have hterms : (∑ word' ∈ R.derivatives,
          |polySourceChildWeightFactor F t.band a B K word'|) ≤
        ∑ a' ∈ (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band α M).terms,
          ∑ word' ∈ R.derivatives,
            |polySourceChildWeightFactor F t.band a' B K word'| :=
      Finset.single_le_sum
        (f := fun a' => ∑ word' ∈ R.derivatives,
          |polySourceChildWeightFactor F t.band a' B K word'|)
        (fun a' _ => Finset.sum_nonneg fun w' _ => abs_nonneg _) ha
    have hsum : |polySourceChildWeightFactor F t.band a B K word| ≤ Fb t (q, α, M) := by
      refine hword.trans (hterms.trans ?_)
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    linarith [le_abs_self (polySourceChildWeightFactor F t.band a B K word)]

end Hilbert16.PacketCalculus.SourceAlgebra
