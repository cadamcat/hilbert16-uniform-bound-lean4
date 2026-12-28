import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedRawChildGrowth
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceChildEvaluations
/-! # Common finite jet envelopes for original weighted input children -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceAlgebra
  Hilbert16.ExponentialMonomial
open scoped BigOperators

/-- Finite actual child sets and derivative words have one envelope for
all their original Leibniz prefactors and child counts. -/
theorem exists_weighted_child_finite_envelope {m n k s : ℕ} (F : FlagSignature m k)
    (j : Fin m) (children : Fin s → Finset ℝ)
    (words : Finset (List (ComplexDerivativeSlot (n + k)))) (Bw K : Fin s → ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i, (children i).card ≤ M ∧
      ∀ a ∈ children i, ∀ word ∈ words,
        polySourceChildWeightFactor F j a (Bw i) (K i) word ≤ M := by
  classical
  let G : Fin s → ℝ := fun i => (children i).card +
    ∑ a ∈ children i, ∑ word ∈ words, |polySourceChildWeightFactor F j a (Bw i) (K i) word|
  have hG : ∀ i, 0 ≤ G i := fun i =>
    add_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun word _ => abs_nonneg _)
  let M : ℝ := 1 + ∑ i, G i
  refine ⟨M, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hG i), ?_⟩
  intro i
  have hi : G i ≤ ∑ i, G i := Finset.single_le_sum (fun i _ => hG i) (Finset.mem_univ i)
  have hGM : G i ≤ M := hi.trans (le_add_of_nonneg_left zero_le_one)
  constructor
  · exact (le_add_of_nonneg_right
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun word _ => abs_nonneg _)).trans hGM
  · intro a ha word hw
    have hword : |polySourceChildWeightFactor F j a (Bw i) (K i) word| ≤
        ∑ w ∈ words, |polySourceChildWeightFactor F j a (Bw i) (K i) w| :=
      Finset.single_le_sum
        (f := fun w => |polySourceChildWeightFactor F j a (Bw i) (K i) w|)
        (fun w _ => abs_nonneg _) hw
    have hchild : (∑ w ∈ words, |polySourceChildWeightFactor F j a (Bw i) (K i) w|) ≤
        ∑ v ∈ children i, ∑ w ∈ words, |polySourceChildWeightFactor F j v (Bw i) (K i) w| :=
      Finset.single_le_sum
        (f := fun v => ∑ w ∈ words, |polySourceChildWeightFactor F j v (Bw i) (K i) w|)
        (fun v _ => Finset.sum_nonneg fun w _ => abs_nonneg _) ha
    exact (le_abs_self _).trans (hword.trans (hchild.trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hGM)))

/-- The original input families share one finite jet constant and one
threshold for every retained raw child. Each child's exact owning exponent
survives, and the positive loss is fixed before these constants are chosen.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158,288–313. -/
theorem common_weighted_raw_child_jet_growth
    {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketTuple C s)
    {R L : PacketRequest m n k b} {ι : Type}
    (tests : ControlledPacketTests F b R ι)
    (E : ∀ i p, PacketEvaluation (A.core i) (tests.test p))
    (bounds : ∀ i, DifferentiatedPacketBounds tests (E i))
    {K : Fin s → ℝ} (hK : ∀ i, 0 ≤ K i)
    (growth : ∀ i, PacketLabelGrowth tests (E i) L (K i))
    (hwords : R.derivatives ⊆ L.derivatives) (η : ℝ) (hη : 0 < η)
    (hside : ∀ i, 2 * (K i + 1) / (η / 2) ≤ R.minimumSideWeight)
    (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) {budget : ℝ}
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget)
    (hlabels : ∀ i a, a ∈ (trunc i).terms → (sign, PacketLabel.child j 0 a) ∈ L.labels) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ i, ((trunc i).terms.card : ℝ) ≤ M) ∧
      ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
        ∀ i p a, a ∈ (trunc i).terms → ∀ word ∈ R.derivatives, ∀ z,
          z ∈ ((tests.test p).geometry.room sign j).fringe →
          (tests.test p).InWindow H z.re →
          ‖weightedRawChildJet (E i p) sign j 0 a word z‖ ≤
            M * Real.exp (-(a - η) *
              (((tests.test p).geometry.determination sign j).scale j z).re) := by
  classical
  choose Bw hBw H hH hbound using fun i => weighted_raw_child_jet_growth
    (bounds i) (hK i) (growth i) hwords η hη (hside i)
  obtain ⟨M, hM, hfinite⟩ := exists_weighted_child_finite_envelope F j
    (fun i => (trunc i).terms) R.derivatives Bw K
  let threshold : RateThreshold m := ⟨(List.finRange s).flatMap fun i => (H i).comparisons⟩
  have hmem : ∀ i e, e ∈ (H i).comparisons → e ∈ threshold.comparisons :=
    fun i e he => List.mem_flatMap.mpr ⟨i, by simp, he⟩
  refine ⟨M, hM, fun i => (hfinite i).1, threshold, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
    exact hH i e hi
  · rintro i p a ha word hw z hz ⟨after,hr⟩
    exact (hbound i p sign j hj 0 a (hlabels i a ha) word hw z hz
      ⟨after,fun e he => hr e (hmem i e he)⟩).trans
        (mul_le_mul_of_nonneg_right ((hfinite i).2 a ha word hw) (Real.exp_nonneg _))

end Hilbert16.AnalyticOperations
