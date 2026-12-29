import Hilbert16.OneRateLayers.ReducedSystemDefs
import Hilbert16.OneRateLayers.ComparisonDefs
/-!
# Endpoint monomials and fixed-side tails of the reduced transform

Norm bounds of endpoint monomials, the finite enumeration of side indices of bounded charge, the
reindexing of fast indices by their two sides, and the summability and Gevrey bounds of the fixed-side
tails of the transform coefficients.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.EndpointBasics

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

theorem norm_fastMonomial_le_radius {n : ℕ} (E : ComplexSpace n)
    (μ : Fin n → ℕ) {A : ℝ} (hE : ∀ i, ‖E i‖ ≤ A) :
    ‖fastMonomial E μ‖ ≤ A ^ additiveFastDegree μ := by
  unfold fastMonomial additiveFastDegree
  calc
    ‖∏ i, E i ^ μ i‖ ≤ ∏ i, ‖E i ^ μ i‖ := Finset.norm_prod_le _ _
    _ = ∏ i, ‖E i‖ ^ μ i := by simp
    _ ≤ ∏ i, A ^ μ i := by
      refine Finset.prod_le_prod₀ (fun i hi => pow_nonneg (norm_nonneg _) _) ?_
      intro i hi
      exact pow_le_pow_left₀ (norm_nonneg _) (hE i) _
    _ = A ^ ∑ i, μ i := by rw [Finset.prod_pow_eq_pow_sum]

theorem norm_layerAmplitude_fastMonomial_le_radius
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)) (μ : LayerFastIndex S) :
    ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ ≤
      N.fastRadius ^ additiveFastDegree μ := by
  rcases hw with ⟨he, hd, _, _⟩
  have hroom : 16 * B.amplitude < N.fastRadius :=
    lt_of_lt_of_le B.amplitude_room
      (le_trans (min_le_right _ _) (min_le_right _ _))
  have hAmp : 2 * B.amplitude ≤ N.fastRadius := by nlinarith [B.amplitude_positive]
  apply norm_fastMonomial_le_radius
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro i
    simpa only [Fin.append_left] using
      (norm_le_pi_norm w.1 i).trans (le_trans he.le hAmp)
  · intro i
    simpa only [Fin.append_right] using
      (norm_le_pi_norm w.2.1 i).trans (le_trans hd.le hAmp)

theorem finite_sideIndices (n K : ℕ) :
    {m : Fin n → ℕ | ∀ i, m i ≤ K}.Finite := by
  exact Set.Finite.pi' (fun _ => Set.finite_le_nat K)

theorem tsum_layerIndex_eq_tsum_sidePair {S : LayerSpec}
    (f : LayerFastIndex S → ℝ) :
    ∑' μ, f μ = ∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ),
      f (Fin.append p.1 p.2) := by
  change (∑' μ : Fin (S.left.count + S.right.count) → ℕ, f μ) = _
  exact (Fin.appendEquiv S.left.count S.right.count).tsum_eq f |>.symm

theorem layerLeftCoordinate_le_of_charge_le {S : LayerSpec}
    {μ : LayerFastIndex S} {K : ℕ} (hμ : layerLeftCharge S μ ≤ K)
    (i : Fin S.left.count) : μ (Fin.castAdd S.right.count i) ≤ K := by
  have hweight : 1 ≤ S.left.weight i := Nat.succ_le_of_lt (S.left.positive i)
  calc
    μ (Fin.castAdd S.right.count i) = 1 * μ (Fin.castAdd S.right.count i) := by simp
    _ ≤ S.left.weight i * μ (Fin.castAdd S.right.count i) :=
      Nat.mul_le_mul_right _ hweight
    _ ≤ ∑ j, S.left.weight j * μ (Fin.castAdd S.right.count j) :=
      Finset.single_le_sum (f := fun j : Fin S.left.count =>
        S.left.weight j * μ (Fin.castAdd S.right.count j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ K := hμ

theorem layerRightCoordinate_le_of_charge_le {S : LayerSpec}
    {μ : LayerFastIndex S} {K : ℕ} (hμ : layerRightCharge S μ ≤ K)
    (i : Fin S.right.count) : μ (Fin.natAdd S.left.count i) ≤ K := by
  have hweight : 1 ≤ S.right.weight i := Nat.succ_le_of_lt (S.right.positive i)
  calc
    μ (Fin.natAdd S.left.count i) = 1 * μ (Fin.natAdd S.left.count i) := by simp
    _ ≤ S.right.weight i * μ (Fin.natAdd S.left.count i) :=
      Nat.mul_le_mul_right _ hweight
    _ ≤ ∑ j, S.right.weight j * μ (Fin.natAdd S.left.count j) :=
      Finset.single_le_sum (f := fun j : Fin S.right.count =>
        S.right.weight j * μ (Fin.natAdd S.left.count j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ K := hμ

theorem additiveFastDegree_append {a b : ℕ} (m : Fin a → ℕ) (n : Fin b → ℕ) :
    additiveFastDegree (Fin.append m n) = additiveFastDegree m + additiveFastDegree n := by
  simp only [additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem summable_leftSideMajorantFamily
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (K j : ℕ) :
    Summable (fun p : ({m : Fin S.left.count → ℕ // ∀ i, m i ≤ K} ×
        (Fin S.right.count → ℕ)) =>
      N.majorant true (.left p.1.1) j p.2 *
        N.fastRadius ^ (additiveFastDegree p.1.1 + additiveFastDegree p.2)) := by
  classical
  letI : Fintype {m : Fin S.left.count → ℕ // ∀ i, m i ≤ K} :=
    (finite_sideIndices S.left.count K).fintype
  let f : ({m : Fin S.left.count → ℕ // ∀ i, m i ≤ K} ×
      (Fin S.right.count → ℕ)) → ℝ := fun p =>
    N.majorant true (.left p.1.1) j p.2 *
      N.fastRadius ^ (additiveFastDegree p.1.1 + additiveFastDegree p.2)
  have hf0 : ∀ p, 0 ≤ f p := by
    intro p
    exact mul_nonneg (N.majorant_nonnegative true (.left p.1.1) j p.2)
      (pow_nonneg N.fast_positive.le _)
  rw [summable_prod_of_nonneg hf0]
  constructor
  · intro m
    have hs := (N.summable true (.left m.1) j).mul_left
      (N.fastRadius ^ additiveFastDegree m.1)
    simpa [f, LayerTailRequest.dimension, pow_add, mul_assoc, mul_comm, mul_left_comm] using hs
  · exact Summable.of_finite

theorem summable_rightSideMajorantFamily
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (K j : ℕ) :
    Summable (fun p : ({n : Fin S.right.count → ℕ // ∀ i, n i ≤ K} ×
        (Fin S.left.count → ℕ)) =>
      N.majorant true (.right p.1.1) j p.2 *
        N.fastRadius ^ (additiveFastDegree p.1.1 + additiveFastDegree p.2)) := by
  classical
  letI : Fintype {n : Fin S.right.count → ℕ // ∀ i, n i ≤ K} :=
    (finite_sideIndices S.right.count K).fintype
  let f : ({n : Fin S.right.count → ℕ // ∀ i, n i ≤ K} ×
      (Fin S.left.count → ℕ)) → ℝ := fun p =>
    N.majorant true (.right p.1.1) j p.2 *
      N.fastRadius ^ (additiveFastDegree p.1.1 + additiveFastDegree p.2)
  have hf0 : ∀ p, 0 ≤ f p := by
    intro p
    exact mul_nonneg (N.majorant_nonnegative true (.right p.1.1) j p.2)
      (pow_nonneg N.fast_positive.le _)
  rw [summable_prod_of_nonneg hf0]
  constructor
  · intro n
    have hs := (N.summable true (.right n.1) j).mul_left
      (N.fastRadius ^ additiveFastDegree n.1)
    simpa [f, LayerTailRequest.dimension, pow_add, mul_assoc, mul_comm, mul_left_comm] using hs
  · exact Summable.of_finite

end Hilbert16.OneRateLayers.EndpointBasics
