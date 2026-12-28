import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Endpoint monomials and fixed-side tails of the reduced transform

Norm bounds of endpoint monomials, the finite enumeration of side indices of bounded charge, the
reindexing of fast indices by their two sides, and the summability and Gevrey bounds of the fixed-side
tails of the transform coefficients.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.EndpointBasics

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

theorem endpointPoint_mem_oneRateBox
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) {s u : ℂ} {w : LayerBoundedPoint S}
    (hs : s ∈ layerTimeRoom (2 * N.timeRadius))
    (hu : ‖u - (S.base.stateCenter : ℂ)‖ < 3 * N.stateRadius)
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)) :
    (s, u, w.2.2.2) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) := by
  rcases hs with ⟨t, ht, hst⟩
  rcases hw with ⟨_, _, _, hη⟩
  have hpar : 16 * B.parameterRadius < N.parameterRadius :=
    lt_of_lt_of_le B.parameter_room
      (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨⟨t, ht, ?_⟩, ?_, ?_⟩
  · exact lt_of_lt_of_le hst (by nlinarith [N.time_positive])
  · exact lt_of_lt_of_le hu (by nlinarith [N.state_positive])
  · have hη' : ‖w.2.2.2 - complexify S.base.parameterCenter‖ <
        2 * B.parameterRadius := hη
    exact lt_of_lt_of_le hη' (by nlinarith [N.parameter_positive, hpar])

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

theorem fastMonomial_layerEndpointRight_eq {S : LayerSpec}
    (w : LayerBoundedPoint S) (ζ : ℂ)
    (μ : Fin (S.left.count + S.right.count) → ℕ) :
    fastMonomial (layerEndpointRight S w ζ) μ =
      fastMonomial (Fin.append w.1 w.2.1) μ *
        ζ ^ (∑ i : Fin S.right.count, S.right.weight i * μ (Fin.natAdd S.left.count i)) := by
  change (∏ i : Fin (S.left.count + S.right.count),
      Fin.append w.1 (fun i => w.2.1 i * ζ ^ S.right.weight i) i ^ μ i) =
    (∏ i : Fin (S.left.count + S.right.count), Fin.append w.1 w.2.1 i ^ μ i) *
      ζ ^ (∑ i : Fin S.right.count, S.right.weight i * μ (Fin.natAdd S.left.count i))
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_pow]
  simp_rw [← pow_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem fastMonomial_layerEndpointLeft_eq {S : LayerSpec}
    (w : LayerBoundedPoint S) (ζ : ℂ)
    (μ : Fin (S.left.count + S.right.count) → ℕ) :
    fastMonomial (layerEndpointLeft S w ζ) μ =
      fastMonomial (Fin.append w.1 w.2.1) μ *
        ζ ^ (∑ i : Fin S.left.count, S.left.weight i * μ (Fin.castAdd S.right.count i)) := by
  change (∏ i : Fin (S.left.count + S.right.count),
      Fin.append (fun i => w.1 i * ζ ^ S.left.weight i) w.2.1 i ^ μ i) =
    (∏ i : Fin (S.left.count + S.right.count), Fin.append w.1 w.2.1 i ^ μ i) *
      ζ ^ (∑ i : Fin S.left.count, S.left.weight i * μ (Fin.castAdd S.right.count i))
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_pow]
  simp_rw [← pow_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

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

theorem norm_layerEndpointRight_fastMonomial_le_radius
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)) (ζ : ℂ) (μ : Fin (S.left.count + S.right.count) → ℕ) :
    ‖fastMonomial (layerEndpointRight S w ζ) μ‖ ≤
      N.fastRadius ^ additiveFastDegree μ * ‖ζ‖ ^
        (∑ i : Fin S.right.count, S.right.weight i * μ (Fin.natAdd S.left.count i)) := by
  rw [fastMonomial_layerEndpointRight_eq]
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (norm_layerAmplitude_fastMonomial_le_radius B hw μ) (by positivity)

theorem norm_layerEndpointLeft_fastMonomial_le_radius
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)) (ζ : ℂ) (μ : Fin (S.left.count + S.right.count) → ℕ) :
    ‖fastMonomial (layerEndpointLeft S w ζ) μ‖ ≤
      N.fastRadius ^ additiveFastDegree μ * ‖ζ‖ ^
        (∑ i : Fin S.left.count, S.left.weight i * μ (Fin.castAdd S.right.count i)) := by
  rw [fastMonomial_layerEndpointLeft_eq]
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (norm_layerAmplitude_fastMonomial_le_radius B hw μ) (by positivity)

theorem finite_sideIndices (n K : ℕ) :
    {m : Fin n → ℕ | ∀ i, m i ≤ K}.Finite := by
  exact Set.Finite.pi' (fun _ => Set.finite_le_nat K)

def boundedSideIndices (n K : ℕ) : Finset (Fin n → ℕ) :=
  (finite_sideIndices n K).toFinset

theorem mem_boundedSideIndices {n K : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i, m i ≤ K) : m ∈ boundedSideIndices n K := by
  change m ∈ (finite_sideIndices n K).toFinset
  exact (finite_sideIndices n K).mem_toFinset.mpr hm

def layerIndexSideEquiv {S : LayerSpec} :
    LayerFastIndex S ≃ (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) := by
  dsimp [LayerFastIndex, layerFastDimension]
  exact (Fin.appendEquiv S.left.count S.right.count).symm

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

def layerTailFixedDegree {S : LayerSpec} : LayerTailRequest S → ℕ
  | .left m => additiveFastDegree m
  | .right n => additiveFastDegree n

theorem additiveFastDegree_tailIndex {S : LayerSpec} (r : LayerTailRequest S)
    (ν : Fin r.dimension → ℕ) :
    additiveFastDegree (r.index ν) = layerTailFixedDegree r + additiveFastDegree ν := by
  cases r with
  | left m => exact additiveFastDegree_append m ν
  | right n =>
    exact (additiveFastDegree_append ν n).trans (Nat.add_comm _ _)

theorem layerLeftCharge_append {S : LayerSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    layerLeftCharge S (Fin.append m n) = ∑ i, S.left.weight i * m i := by
  simp [layerLeftCharge, Fin.append_left]

theorem layerRightCharge_append {S : LayerSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    layerRightCharge S (Fin.append m n) = ∑ i, S.right.weight i * n i := by
  simp [layerRightCharge, Fin.append_right]

theorem chargeRetained_append_iff {S : LayerSpec} (K : ℕ)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    chargeRetained S K (Fin.append m n) ↔
      layerLeftCharge S (Fin.append m n) ≤ K ∨
        layerRightCharge S (Fin.append m n) ≤ K := by
  rfl

theorem summable_fixedTail_transform
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (r : LayerTailRequest S) (j : ℕ)
    {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)) :
    Summable (fun ν : Fin r.dimension → ℕ =>
      N.transform j (r.index ν) x *
        fastMonomial (Fin.append w.1 w.2.1) (r.index ν)) := by
  let c : ℝ := N.fastRadius ^ layerTailFixedDegree r
  have hsum := (N.summable true r j).mul_left c
  apply hsum.of_norm_bounded
  intro ν
  have hcoef : ‖N.transform j (r.index ν) x‖ ≤ N.majorant true r j ν := by
    simpa using N.majorizes true r j ν x hx
  have hmon := norm_layerAmplitude_fastMonomial_le_radius B hw (r.index ν)
  have hdegree := additiveFastDegree_tailIndex r ν
  calc
    ‖N.transform j (r.index ν) x * fastMonomial (Fin.append w.1 w.2.1) (r.index ν)‖
        ≤ ‖N.transform j (r.index ν) x‖ *
          ‖fastMonomial (Fin.append w.1 w.2.1) (r.index ν)‖ := norm_mul_le _ _
    _ ≤ N.majorant true r j ν * N.fastRadius ^ additiveFastDegree (r.index ν) :=
      mul_le_mul hcoef hmon (norm_nonneg _) (N.majorant_nonnegative true r j ν)
    _ = c * (N.majorant true r j ν * N.fastRadius ^ additiveFastDegree ν) := by
      dsimp [c]
      rw [hdegree, pow_add]
      ring

theorem norm_fixedTail_term_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (r : LayerTailRequest S) (j : ℕ)
    {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)) (ν : Fin r.dimension → ℕ) :
    ‖N.transform j (r.index ν) x *
        fastMonomial (Fin.append w.1 w.2.1) (r.index ν)‖ ≤
      N.fastRadius ^ layerTailFixedDegree r *
        (N.majorant true r j ν * N.fastRadius ^ additiveFastDegree ν) := by
  have hcoef : ‖N.transform j (r.index ν) x‖ ≤ N.majorant true r j ν := by
    simpa using N.majorizes true r j ν x hx
  have hmon := norm_layerAmplitude_fastMonomial_le_radius B hw (r.index ν)
  have hdegree := additiveFastDegree_tailIndex r ν
  calc
    ‖N.transform j (r.index ν) x * fastMonomial (Fin.append w.1 w.2.1) (r.index ν)‖
        ≤ ‖N.transform j (r.index ν) x‖ *
          ‖fastMonomial (Fin.append w.1 w.2.1) (r.index ν)‖ := norm_mul_le _ _
    _ ≤ N.majorant true r j ν * N.fastRadius ^ additiveFastDegree (r.index ν) :=
      mul_le_mul hcoef hmon (norm_nonneg _) (N.majorant_nonnegative true r j ν)
    _ = N.fastRadius ^ layerTailFixedDegree r *
        (N.majorant true r j ν * N.fastRadius ^ additiveFastDegree ν) := by
      rw [hdegree, pow_add]
      ring

theorem norm_fixedTail_tsum_le_gevery
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (r : LayerTailRequest S) (j : ℕ)
    {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)) :
    ‖∑' ν : Fin r.dimension → ℕ,
      N.transform j (r.index ν) x *
        fastMonomial (Fin.append w.1 w.2.1) (r.index ν)‖ ≤
      N.fastRadius ^ layerTailFixedDegree r *
        (N.constant true r ^ (j + 1) * (j.factorial : ℝ)) := by
  let f : (Fin r.dimension → ℕ) → ℂ := fun ν =>
    N.transform j (r.index ν) x * fastMonomial (Fin.append w.1 w.2.1) (r.index ν)
  let c : ℝ := N.fastRadius ^ layerTailFixedDegree r
  have hf : Summable f := by
    simpa [f] using summable_fixedTail_transform B r j hx hw
  have hg : Summable (fun ν : Fin r.dimension → ℕ =>
      c * (N.majorant true r j ν * N.fastRadius ^ additiveFastDegree ν)) :=
    (N.summable true r j).mul_left c
  have hc : 0 ≤ c := by
    dsimp [c]
    exact pow_nonneg N.fast_positive.le _
  have hpoint : ∀ ν : Fin r.dimension → ℕ, ‖f ν‖ ≤
      c * (N.majorant true r j ν * N.fastRadius ^ additiveFastDegree ν) := by
    intro ν
    simpa [f, c] using norm_fixedTail_term_le B r j hx hw ν
  calc
    ‖∑' ν, f ν‖ ≤ ∑' ν, ‖f ν‖ := norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' ν, c * (N.majorant true r j ν * N.fastRadius ^ additiveFastDegree ν) :=
      hf.norm.tsum_le_tsum hpoint hg
    _ = c * ∑' ν, N.majorant true r j ν * N.fastRadius ^ additiveFastDegree ν := by
      rw [tsum_mul_left]
    _ ≤ c * (N.constant true r ^ (j + 1) * (j.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (N.gevrey true r j) hc
    _ = N.fastRadius ^ layerTailFixedDegree r *
        (N.constant true r ^ (j + 1) * (j.factorial : ℝ)) := by rfl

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

theorem norm_pow_le_norm_of_pos {z : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hz : ‖z‖ ≤ 1) : ‖z‖ ^ n ≤ ‖z‖ := by
  calc
    ‖z‖ ^ n = ‖z‖ ^ (1 + (n - 1)) := by rw [Nat.add_sub_of_le hn]
    _ = ‖z‖ * ‖z‖ ^ (n - 1) := by rw [pow_add, pow_one]
    _ ≤ ‖z‖ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz) (norm_nonneg _)
    _ = ‖z‖ := by simp

theorem layerRightCharge_pos_of_coordinate {S : LayerSpec}
    {μ : LayerFastIndex S} (i : Fin S.right.count)
    (hi : μ (Fin.natAdd S.left.count i) ≠ 0) : 0 < layerRightCharge S μ := by
  have hμ : 1 ≤ μ (Fin.natAdd S.left.count i) := Nat.one_le_iff_ne_zero.mpr hi
  have hw : 1 ≤ S.right.weight i := Nat.succ_le_of_lt (S.right.positive i)
  have hterm : 1 ≤ S.right.weight i * μ (Fin.natAdd S.left.count i) := by
    simpa using Nat.mul_le_mul hw hμ
  have hsum : S.right.weight i * μ (Fin.natAdd S.left.count i) ≤ layerRightCharge S μ := by
    unfold layerRightCharge
    exact Finset.single_le_sum (f := fun j : Fin S.right.count =>
      S.right.weight j * μ (Fin.natAdd S.left.count j))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hterm hsum)

theorem layerLeftCharge_pos_of_coordinate {S : LayerSpec}
    {μ : LayerFastIndex S} (i : Fin S.left.count)
    (hi : μ (Fin.castAdd S.right.count i) ≠ 0) : 0 < layerLeftCharge S μ := by
  have hμ : 1 ≤ μ (Fin.castAdd S.right.count i) := Nat.one_le_iff_ne_zero.mpr hi
  have hw : 1 ≤ S.left.weight i := Nat.succ_le_of_lt (S.left.positive i)
  have hterm : 1 ≤ S.left.weight i * μ (Fin.castAdd S.right.count i) := by
    simpa using Nat.mul_le_mul hw hμ
  have hsum : S.left.weight i * μ (Fin.castAdd S.right.count i) ≤ layerLeftCharge S μ := by
    unfold layerLeftCharge
    exact Finset.single_le_sum (f := fun j : Fin S.left.count =>
      S.left.weight j * μ (Fin.castAdd S.right.count j))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hterm hsum)

theorem layerRightCharge_append_eq_zero_iff {S : LayerSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    layerRightCharge S (Fin.append m n) = 0 ↔ n = 0 := by
  constructor
  · intro h
    funext i
    by_contra hi
    have hcoord : (Fin.append m n) (Fin.natAdd S.left.count i) ≠ 0 := by
      intro hzero
      apply hi
      simpa only [Fin.append_right, Pi.zero_apply] using hzero
    have hp := layerRightCharge_pos_of_coordinate i hcoord
    rw [h] at hp
    exact (Nat.lt_irrefl 0) hp
  · intro hn
    subst n
    rw [layerRightCharge_append]
    simp

theorem layerLeftCharge_append_eq_zero_iff {S : LayerSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    layerLeftCharge S (Fin.append m n) = 0 ↔ m = 0 := by
  constructor
  · intro h
    funext i
    by_contra hi
    have hcoord : (Fin.append m n) (Fin.castAdd S.right.count i) ≠ 0 := by
      intro hzero
      apply hi
      simpa only [Fin.append_left, Pi.zero_apply] using hzero
    have hp := layerLeftCharge_pos_of_coordinate i hcoord
    rw [h] at hp
    exact (Nat.lt_irrefl 0) hp
  · intro hm
    subst m
    rw [layerLeftCharge_append]
    simp

end Hilbert16.OneRateLayers.EndpointBasics
