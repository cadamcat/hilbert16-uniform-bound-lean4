import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeStripBasics
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.EndpointTransformBasics
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChargeTransformAnalytic
import Hilbert16.OneRateLayers.Pending.DriftBounds
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The reduced transform at the endpoint layers
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem endpointPoint_mem_oneRateBox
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

private theorem norm_fastMonomial_le_radius {n : ℕ} (E : ComplexSpace n)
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

private theorem fastMonomial_layerEndpointRight_eq {S : LayerSpec}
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

private theorem fastMonomial_layerEndpointLeft_eq {S : LayerSpec}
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

private theorem norm_layerAmplitude_fastMonomial_le_radius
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

private theorem norm_layerEndpointRight_fastMonomial_le_radius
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

private theorem norm_layerEndpointLeft_fastMonomial_le_radius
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

private theorem finite_sideIndices (n K : ℕ) :
    {m : Fin n → ℕ | ∀ i, m i ≤ K}.Finite := by
  exact Set.Finite.pi' (fun _ => Set.finite_le_nat K)

private def boundedSideIndices (n K : ℕ) : Finset (Fin n → ℕ) :=
  (finite_sideIndices n K).toFinset

private theorem mem_boundedSideIndices {n K : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i, m i ≤ K) : m ∈ boundedSideIndices n K := by
  change m ∈ (finite_sideIndices n K).toFinset
  exact (finite_sideIndices n K).mem_toFinset.mpr hm

private def layerIndexSideEquiv {S : LayerSpec} :
    LayerFastIndex S ≃ (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) := by
  dsimp [LayerFastIndex, layerFastDimension]
  exact (Fin.appendEquiv S.left.count S.right.count).symm

private theorem tsum_layerIndex_eq_tsum_sidePair {S : LayerSpec}
    (f : LayerFastIndex S → ℝ) :
    ∑' μ, f μ = ∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ),
      f (Fin.append p.1 p.2) := by
  change (∑' μ : Fin (S.left.count + S.right.count) → ℕ, f μ) = _
  exact (Fin.appendEquiv S.left.count S.right.count).tsum_eq f |>.symm

private theorem layerLeftCoordinate_le_of_charge_le {S : LayerSpec}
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

private theorem layerRightCoordinate_le_of_charge_le {S : LayerSpec}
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

private theorem additiveFastDegree_append {a b : ℕ} (m : Fin a → ℕ) (n : Fin b → ℕ) :
    additiveFastDegree (Fin.append m n) = additiveFastDegree m + additiveFastDegree n := by
  simp only [additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private def layerTailFixedDegree {S : LayerSpec} : LayerTailRequest S → ℕ
  | .left m => additiveFastDegree m
  | .right n => additiveFastDegree n

private theorem additiveFastDegree_tailIndex {S : LayerSpec} (r : LayerTailRequest S)
    (ν : Fin r.dimension → ℕ) :
    additiveFastDegree (r.index ν) = layerTailFixedDegree r + additiveFastDegree ν := by
  cases r with
  | left m => exact additiveFastDegree_append m ν
  | right n =>
    exact (additiveFastDegree_append ν n).trans (Nat.add_comm _ _)

private theorem layerLeftCharge_append {S : LayerSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    layerLeftCharge S (Fin.append m n) = ∑ i, S.left.weight i * m i := by
  simp [layerLeftCharge, Fin.append_left]

private theorem layerRightCharge_append {S : LayerSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    layerRightCharge S (Fin.append m n) = ∑ i, S.right.weight i * n i := by
  simp [layerRightCharge, Fin.append_right]

private theorem chargeRetained_append_iff {S : LayerSpec} (K : ℕ)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    chargeRetained S K (Fin.append m n) ↔
      layerLeftCharge S (Fin.append m n) ≤ K ∨
        layerRightCharge S (Fin.append m n) ≤ K := by
  rfl

private theorem summable_fixedTail_transform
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

private theorem norm_fixedTail_term_le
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

private theorem norm_fixedTail_tsum_le_gevery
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

private theorem summable_leftSideMajorantFamily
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

private theorem summable_rightSideMajorantFamily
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

private theorem norm_pow_le_norm_of_pos {z : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hz : ‖z‖ ≤ 1) : ‖z‖ ^ n ≤ ‖z‖ := by
  calc
    ‖z‖ ^ n = ‖z‖ ^ (1 + (n - 1)) := by rw [Nat.add_sub_of_le hn]
    _ = ‖z‖ * ‖z‖ ^ (n - 1) := by rw [pow_add, pow_one]
    _ ≤ ‖z‖ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz) (norm_nonneg _)
    _ = ‖z‖ := by simp

private theorem layerRightCharge_pos_of_coordinate {S : LayerSpec}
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

private theorem layerLeftCharge_pos_of_coordinate {S : LayerSpec}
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

private theorem layerRightCharge_append_eq_zero_iff {S : LayerSpec}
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

private theorem layerLeftCharge_append_eq_zero_iff {S : LayerSpec}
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

private theorem factorial_le_succ_pow (j : ℕ) : j.factorial ≤ (j + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ _
      _ ≤ (j + 1) * (j + 1) ^ j := Nat.mul_le_mul_left _ ih
      _ = (j + 1) ^ (j + 1) := by rw [← pow_succ']
      _ ≤ (j + 1 + 1) ^ (j + 1) := Nat.pow_le_pow_left (Nat.le_succ _) _

private theorem norm_hpow_factorial_le {h : ℂ} {J j : ℕ} {δ : ℝ} (hj : j < J)
    (hδ : ‖h‖ * (J + 1) ≤ δ) :
    ‖h‖ ^ j * (j.factorial : ℝ) ≤ δ ^ j := by
  have hfac : j.factorial ≤ (J + 1) ^ j :=
    le_trans (factorial_le_succ_pow j)
      (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_of_lt hj)) j)
  have hfacR : (j.factorial : ℝ) ≤ ((J : ℝ) + 1) ^ j := by
    have hcast : (j.factorial : ℝ) ≤ (((J + 1) ^ j : ℕ) : ℝ) := by exact_mod_cast hfac
    have hpow : (((J + 1) ^ j : ℕ) : ℝ) = ((J : ℝ) + 1) ^ j := by
      rw [Nat.cast_pow]
      push_cast
      rfl
    simpa [hpow] using hcast
  have hbase : 0 ≤ ‖h‖ * ((J : ℝ) + 1) :=
    mul_nonneg (norm_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  calc
    ‖h‖ ^ j * (j.factorial : ℝ) ≤ ‖h‖ ^ j * ((J : ℝ) + 1) ^ j :=
      mul_le_mul_of_nonneg_left hfacR (pow_nonneg (norm_nonneg _) _)
    _ = (‖h‖ * ((J : ℝ) + 1)) ^ j := by rw [mul_pow]
    _ ≤ δ ^ j := pow_le_pow_left₀ hbase hδ _

private theorem sum_half_geometric_le (J : ℕ) :
    ∑ j ∈ Finset.range J, ((1 : ℝ) / 2) ^ j ≤ 2 :=
  (summable_geometric_two.sum_le_tsum (Finset.range J)
    (fun i _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) i)).trans
    (le_of_eq tsum_geometric_two)

private theorem gevery_clock_sum_le {J : ℕ} {h : ℂ} {δ C : ℝ} (hC : 0 ≤ C)
    (hδC : δ * C ≤ 1 / 2) (hclock : ‖h‖ * (J + 1) ≤ δ) :
    ∑ j ∈ Finset.range J, ‖h‖ ^ j * (C ^ (j + 1) * (j.factorial : ℝ)) ≤ 2 * C := by
  have hδ0 : 0 ≤ δ :=
    le_trans (mul_nonneg (norm_nonneg _) (add_nonneg (Nat.cast_nonneg J) zero_le_one)) hclock
  have hδC0 : 0 ≤ δ * C := mul_nonneg hδ0 hC
  have hterm : ∀ j ∈ Finset.range J,
      ‖h‖ ^ j * (C ^ (j + 1) * (j.factorial : ℝ)) ≤ C * ((1 : ℝ) / 2) ^ j := by
    intro j hj
    have hpow := norm_hpow_factorial_le (Finset.mem_range.mp hj) hclock
    calc
      ‖h‖ ^ j * (C ^ (j + 1) * (j.factorial : ℝ))
          = C * (C ^ j * (‖h‖ ^ j * (j.factorial : ℝ))) := by
            rw [pow_succ']
            ring
      _ ≤ C * (C ^ j * δ ^ j) := by
            apply mul_le_mul_of_nonneg_left _ hC
            exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hC _)
      _ = C * (δ * C) ^ j := by
            rw [mul_pow]
            ring
      _ ≤ C * ((1 : ℝ) / 2) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδC0 hδC _) hC
  calc
    ∑ j ∈ Finset.range J, ‖h‖ ^ j * (C ^ (j + 1) * (j.factorial : ℝ))
        ≤ ∑ j ∈ Finset.range J, C * ((1 : ℝ) / 2) ^ j := Finset.sum_le_sum hterm
    _ = C * ∑ j ∈ Finset.range J, ((1 : ℝ) / 2) ^ j := by rw [Finset.mul_sum]
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (sum_half_geometric_le J) hC
    _ = 2 * C := by ring

private theorem amplitude_ratio_le_one
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) :
    2 * B.amplitude / N.fastRadius ≤ 1 := by
  have hroom : 16 * B.amplitude < N.fastRadius :=
    lt_of_lt_of_le B.amplitude_room
      (le_trans (min_le_right _ _) (min_le_right _ _))
  rw [div_le_one N.fast_positive]
  have htwo : 2 * B.amplitude ≤ 16 * B.amplitude := by nlinarith [B.amplitude_positive]
  exact htwo.trans hroom.le

private theorem ratio_pow_le_ratio {r : ℝ} {n : ℕ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hn : 1 ≤ n) :
    r ^ n ≤ r := by
  calc
    r ^ n = r ^ (1 + (n - 1)) := by rw [Nat.add_sub_of_le hn]
    _ = r * r ^ (n - 1) := by rw [pow_add, pow_one]
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) hr0
    _ = r := by simp

private theorem pure_denominator_pos
    {S : LayerSpec} {R : LayerRectification S} (N : LayerFormalNormalization R) :
    0 < 1 + N.constant true (.left 0) + N.constant true (.right 0) := by
  exact add_pos (add_pos one_pos (N.constant_positive true (.left 0)))
    (N.constant_positive true (.right 0))

private theorem pure_side_clock_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (hB : B.amplitude ≤ layerChargeAmplitude N) {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : C ≤ 1 + N.constant true (.left 0) + N.constant true (.right 0)) :
    2 * (2 * B.amplitude / N.fastRadius) * C ≤ N.stateRadius / 64 := by
  set den : ℝ := 1 + N.constant true (.left 0) + N.constant true (.right 0)
  have hden : 0 < den := by simpa [den] using pure_denominator_pos N
  have hfast : 0 < N.fastRadius := N.fast_positive
  have hA : B.amplitude ≤ N.stateRadius * N.fastRadius / (256 * den) :=
    hB.trans (min_le_right _ _)
  have hposDen : 0 < 256 * den := mul_pos (by norm_num) hden
  have hmul : B.amplitude * (256 * den) ≤ N.stateRadius * N.fastRadius := by
    have := mul_le_mul_of_nonneg_right hA hposDen.le
    simpa [div_mul_cancel₀ _ hposDen.ne'] using this
  have hdiv : B.amplitude / N.fastRadius ≤ N.stateRadius / (256 * den) := by
    rw [div_le_div_iff₀ hfast hposDen]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hfour : 4 * (B.amplitude / N.fastRadius) * C ≤
      4 * (N.stateRadius / (256 * den)) * C := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 4)) hC0
  have hrewrite : 4 * (N.stateRadius / (256 * den)) * C =
      N.stateRadius * C / (64 * den) := by
    have h256 : (256 : ℝ) = 4 * 64 := by norm_num
    rw [h256]
    field_simp [hden.ne']
  have hfinal : N.stateRadius * C / (64 * den) ≤ N.stateRadius / 64 := by
    have h64 : (0 : ℝ) < 64 := by norm_num
    rw [div_le_div_iff₀ (mul_pos h64 hden) h64]
    have hcd : C * 64 ≤ den * 64 := mul_le_mul_of_nonneg_right hC (by norm_num)
    nlinarith [N.state_positive]
  calc
    2 * (2 * B.amplitude / N.fastRadius) * C
        = 4 * (B.amplitude / N.fastRadius) * C := by ring
    _ ≤ 4 * (N.stateRadius / (256 * den)) * C := hfour
    _ = N.stateRadius * C / (64 * den) := hrewrite
    _ ≤ N.stateRadius / 64 := hfinal

private theorem fin_append_zero {a b : ℕ} :
    Fin.append (0 : Fin a → ℕ) (0 : Fin b → ℕ) = 0 := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [Fin.append_left]
  · intro j
    simp [Fin.append_right]

private theorem transform_zero_index
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R} (j : ℕ)
    {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) :
    N.transform j (0 : LayerFastIndex S) x = 0 := by
  apply N.equations.transform_balanced j (0 : LayerFastIndex S) x hx
  simp [layerImbalance, layerLeftCharge, layerRightCharge]

private theorem additiveFastDegree_pos_of_ne_zero {n : ℕ} {μ : Fin n → ℕ} (hμ : μ ≠ 0) :
    1 ≤ additiveFastDegree μ := by
  by_contra h
  have hzero : additiveFastDegree μ = 0 := Nat.lt_one_iff.mp (by simpa using h)
  have hcoord : ∀ i, μ i = 0 := by
    intro i
    have hi : μ i ≤ ∑ k, μ k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hsum : ∑ k, μ k = 0 := by simpa [additiveFastDegree] using hzero
    rw [hsum] at hi
    exact Nat.eq_zero_of_le_zero hi
  exact hμ (funext hcoord)

private theorem fastMonomial_append_right_zero {S : LayerSpec} (w : LayerBoundedPoint S)
    (m : Fin S.left.count → ℕ) :
    fastMonomial (Fin.append w.1 w.2.1) (Fin.append m (0 : Fin S.right.count → ℕ)) =
      fastMonomial w.1 m := by
  simp only [fastMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
    pow_zero, Finset.prod_const_one, mul_one]

private theorem fastMonomial_append_left_zero {S : LayerSpec} (w : LayerBoundedPoint S)
    (n : Fin S.right.count → ℕ) :
    fastMonomial (Fin.append w.1 w.2.1)
        (Fin.append (0 : Fin S.left.count → ℕ) n) =
      fastMonomial w.2.1 n := by
  simp only [fastMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
    pow_zero, Finset.prod_const_one, one_mul]

private theorem zero_mem_boundedSideIndices (n K : ℕ) :
    (0 : Fin n → ℕ) ∈ boundedSideIndices n K :=
  mem_boundedSideIndices (fun _ => Nat.zero_le _)

private theorem index_zero_of_fixedDegree {S : LayerSpec} (r : LayerTailRequest S)
    (hr : layerTailFixedDegree r = 0) :
    r.index 0 = (0 : LayerFastIndex S) := by
  cases r with
  | left m =>
      have hm : m = 0 := by
        have hdeg : additiveFastDegree m = 0 := by simpa [layerTailFixedDegree] using hr
        by_contra h
        exact Nat.not_succ_le_zero 0 <| by
          simpa [hdeg] using additiveFastDegree_pos_of_ne_zero h
      subst hm
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro k
        change Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)
          (Fin.castAdd S.right.count k) = 0
        rw [Fin.append_left]
        rfl
      · intro k
        change Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)
          (Fin.natAdd S.left.count k) = 0
        rw [Fin.append_right]
        rfl
  | right n =>
      have hn : n = 0 := by
        have hdeg : additiveFastDegree n = 0 := by simpa [layerTailFixedDegree] using hr
        by_contra h
        exact Nat.not_succ_le_zero 0 <| by
          simpa [hdeg] using additiveFastDegree_pos_of_ne_zero h
      subst hn
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro k
        change Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)
          (Fin.castAdd S.right.count k) = 0
        rw [Fin.append_left]
        rfl
      · intro k
        change Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)
          (Fin.natAdd S.left.count k) = 0
        rw [Fin.append_right]
        rfl

private theorem transform_fixedDegree_zero
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (r : LayerTailRequest S) (hr : layerTailFixedDegree r = 0) (j : ℕ)
    {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) :
    N.transform j (r.index 0) x = 0 := by
  rw [index_zero_of_fixedDegree r hr]
  exact transform_zero_index j hx

private theorem norm_fixedDegreeZero_tail_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (r : LayerTailRequest S) (hr : layerTailFixedDegree r = 0)
    (j : ℕ) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)) :
    ‖∑' ν : Fin r.dimension → ℕ,
        N.transform j (r.index ν) x *
          fastMonomial (Fin.append w.1 w.2.1) (r.index ν)‖ ≤
      (2 * B.amplitude / N.fastRadius) *
        (N.constant true r ^ (j + 1) * (j.factorial : ℝ)) := by
  classical
  rcases hw with ⟨he, hd, hz, hη⟩
  let ρA : ℝ := 2 * B.amplitude / N.fastRadius
  let f : (Fin r.dimension → ℕ) → ℂ := fun ν =>
    N.transform j (r.index ν) x * fastMonomial (Fin.append w.1 w.2.1) (r.index ν)
  let g : (Fin r.dimension → ℕ) → ℝ := fun ν =>
    ρA * (N.majorant true r j ν * N.fastRadius ^ additiveFastDegree ν)
  have hρ0 : 0 ≤ ρA := by
    dsimp [ρA]
    exact div_nonneg (mul_nonneg (by norm_num) B.amplitude_positive.le) N.fast_positive.le
  have hρ1 : ρA ≤ 1 := by simpa [ρA] using amplitude_ratio_le_one B
  have hfast : 0 < N.fastRadius := N.fast_positive
  have hρR : ρA * N.fastRadius = 2 * B.amplitude := by
    dsimp [ρA]
    exact div_mul_cancel₀ _ hfast.ne'
  have hbox : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius) := ⟨he, hd, hz, hη⟩
  have hf : Summable f := by
    simpa [f] using summable_fixedTail_transform B r j hx hbox
  have hg : Summable g := (N.summable true r j).mul_left ρA
  have hzero : f 0 = 0 := by
    simp only [f]
    rw [transform_fixedDegree_zero r hr j hx]
    simp
  have hpoint : ∀ ν, ‖f ν‖ ≤ g ν := by
    intro ν
    by_cases hν : ν = 0
    · subst hν
      rw [hzero]
      simp only [norm_zero, g]
      exact mul_nonneg hρ0 (mul_nonneg (N.majorant_nonnegative true r j 0)
        (pow_nonneg hfast.le _))
    · have hdegν : 1 ≤ additiveFastDegree ν := additiveFastDegree_pos_of_ne_zero hν
      have hdegIdx : additiveFastDegree (r.index ν) = additiveFastDegree ν := by
        rw [additiveFastDegree_tailIndex, hr, Nat.zero_add]
      have hcoef : ‖N.transform j (r.index ν) x‖ ≤ N.majorant true r j ν := by
        simpa using N.majorizes true r j ν x hx
      have hmon : ‖fastMonomial (Fin.append w.1 w.2.1) (r.index ν)‖ ≤
          (2 * B.amplitude) ^ additiveFastDegree (r.index ν) := by
        apply norm_fastMonomial_le_radius
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro k
          simpa [Fin.append_left] using (norm_le_pi_norm w.1 k).trans he.le
        · intro k
          simpa [Fin.append_right] using (norm_le_pi_norm w.2.1 k).trans hd.le
      have hpow : (2 * B.amplitude) ^ additiveFastDegree ν ≤
          ρA * N.fastRadius ^ additiveFastDegree ν := by
        rw [← hρR, mul_pow]
        exact mul_le_mul_of_nonneg_right (ratio_pow_le_ratio hρ0 hρ1 hdegν)
          (pow_nonneg hfast.le _)
      calc
        ‖f ν‖ ≤ ‖N.transform j (r.index ν) x‖ *
            ‖fastMonomial (Fin.append w.1 w.2.1) (r.index ν)‖ := norm_mul_le _ _
        _ ≤ N.majorant true r j ν * (2 * B.amplitude) ^ additiveFastDegree (r.index ν) :=
          mul_le_mul hcoef hmon (norm_nonneg _) (N.majorant_nonnegative true r j ν)
        _ = N.majorant true r j ν * (2 * B.amplitude) ^ additiveFastDegree ν := by
          rw [hdegIdx]
        _ ≤ N.majorant true r j ν * (ρA * N.fastRadius ^ additiveFastDegree ν) :=
          mul_le_mul_of_nonneg_left hpow (N.majorant_nonnegative true r j ν)
        _ = g ν := by
          simp only [g]
          ring
  calc
    ‖∑' ν, f ν‖ ≤ ∑' ν, ‖f ν‖ := norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' ν, g ν := hf.norm.tsum_le_tsum hpoint hg
    _ = ρA * ∑' ν, N.majorant true r j ν * N.fastRadius ^ additiveFastDegree ν := by
      simp only [g]
      rw [tsum_mul_left]
    _ ≤ ρA * (N.constant true r ^ (j + 1) * (j.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (N.gevrey true r j) hρ0
    _ = (2 * B.amplitude / N.fastRadius) *
        (N.constant true r ^ (j + 1) * (j.factorial : ℝ)) := by
      simp [ρA]

private theorem norm_transform_slice_sub
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (j : ℕ) (μ : LayerFastIndex S)
    {w : LayerBoundedPoint S} {s u u' : ℂ} {M : ℝ}
    (hs : s ∈ layerTimeRoom (2 * N.timeRadius))
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius))
    (hM : ∀ z : ℂ, ‖z - (S.base.stateCenter : ℂ)‖ < 3 * N.stateRadius →
      ‖N.transform j μ (s, z, w.2.2.2)‖ ≤ M)
    (hu : u ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius))
    (hu' : u' ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) :
    ‖N.transform j μ (s, u, w.2.2.2) - N.transform j μ (s, u', w.2.2.2)‖ ≤
      (M / N.stateRadius) * ‖u - u'‖ := by
  let c : ℂ := S.base.stateCenter
  let Rs : ℝ := N.stateRadius
  let slice : ℂ → OneRatePoint S.ordinaryDimension := fun z => (s, z, w.2.2.2)
  have hRs : 0 < Rs := by simpa [Rs] using N.state_positive
  have hAn : AnalyticOnNhd ℂ (N.transform j μ)
      (oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) := by
    simpa using N.analytic true j μ
  have hslice : DifferentiableOn ℂ slice (Metric.ball c (3 * Rs)) :=
    (Differentiable.prodMk (differentiable_const s)
      (Differentiable.prodMk differentiable_id (differentiable_const w.2.2.2))).differentiableOn
  have hmaps : MapsTo slice (Metric.ball c (3 * Rs))
      (oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) := by
    intro z hz
    have hz' : ‖z - (S.base.stateCenter : ℂ)‖ < 3 * N.stateRadius := by
      simpa [c, Rs, Metric.mem_ball, dist_eq_norm] using hz
    exact endpointPoint_mem_oneRateBox B hs hz' hw
  have hdiff := hAn.differentiableOn.fun_comp hslice hmaps
  have htwo : Metric.ball c (2 * Rs) ⊆ Metric.ball c (3 * Rs) := by
    intro z hz
    have hz' : ‖z - c‖ < 2 * Rs := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have : ‖z - c‖ < 3 * Rs := lt_trans hz' (by nlinarith [hRs])
    simpa [Metric.mem_ball, dist_eq_norm] using this
  have hderiv := fun (x : ℂ) (hx : x ∈ Metric.ball c (2 * Rs)) => by
    have hxnorm : ‖x - c‖ < 2 * Rs := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hclosed : Metric.closedBall x Rs ⊆ Metric.ball c (3 * Rs) := by
      intro z hz
      have hzle : ‖z - x‖ ≤ Rs := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hdist : ‖z - c‖ ≤ ‖z - x‖ + ‖x - c‖ := by
        rw [← sub_add_sub_cancel z x c]
        exact norm_add_le _ _
      have : ‖z - c‖ < 3 * Rs := by
        exact hdist.trans_lt (by nlinarith [hzle, hxnorm, hRs])
      simpa [Metric.mem_ball, dist_eq_norm] using this
    have hcl := DifferentiableOn.diffContOnCl_ball hdiff hclosed
    have hC : ∀ z ∈ Metric.sphere x Rs, ‖N.transform j μ (slice z)‖ ≤ M := by
      intro z hz
      have hzball : z ∈ Metric.ball c (3 * Rs) :=
        hclosed (Metric.sphere_subset_closedBall hz)
      have hznorm : ‖z - c‖ < 3 * Rs := by simpa [Metric.mem_ball, dist_eq_norm] using hzball
      simpa [slice, c, Rs] using hM z hznorm
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hRs hcl hC
  have hAt := fun (x : ℂ) (hx : x ∈ Metric.ball c (2 * Rs)) =>
    hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (htwo hx))
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le hAt hderiv
    (convex_ball c (2 * Rs)) hu' hu
  simpa [slice, Rs] using hlip

private theorem tsum_eq_of_second {a b : ℕ} (n0 : Fin b → ℕ) (φ : (Fin a → ℕ) → ℝ) :
    ∑' p : (Fin a → ℕ) × (Fin b → ℕ), (if p.2 = n0 then φ p.1 else (0 : ℝ)) =
      ∑' m, φ m := by
  classical
  let g : (Fin a → ℕ) × (Fin b → ℕ) → ℝ := fun p => if p.2 = n0 then φ p.1 else 0
  let ι : (Fin a → ℕ) → (Fin a → ℕ) × (Fin b → ℕ) := fun m => (m, n0)
  have hinj : Function.Injective ι := by
    intro m m' h
    simpa [ι] using congrArg Prod.fst h
  have hsup : Function.support g ⊆ Set.range ι := by
    intro p hp
    have hp' : g p ≠ 0 := by simpa [Function.mem_support] using hp
    have hp0 : p.2 = n0 := by
      by_contra h
      apply hp'
      simp [g, h]
    exact ⟨p.1, Prod.ext rfl hp0.symm⟩
  have heq := hinj.tsum_eq (f := g) hsup
  have hg : ∀ m, g (ι m) = φ m := by
    intro m
    simp [g, ι]
  calc
    ∑' p, g p = ∑' m, g (ι m) := heq.symm
    _ = ∑' m, φ m := tsum_congr hg

private theorem summable_of_second {a b : ℕ} (n0 : Fin b → ℕ) {φ : (Fin a → ℕ) → ℝ}
    (hφ : Summable φ) :
    Summable (fun p : (Fin a → ℕ) × (Fin b → ℕ) => if p.2 = n0 then φ p.1 else (0 : ℝ)) := by
  classical
  let g : (Fin a → ℕ) × (Fin b → ℕ) → ℝ := fun p => if p.2 = n0 then φ p.1 else 0
  let ι : (Fin a → ℕ) → (Fin a → ℕ) × (Fin b → ℕ) := fun m => (m, n0)
  have hinj : Function.Injective ι := by
    intro m m' h
    simpa [ι] using congrArg Prod.fst h
  have hoff : ∀ p, p ∉ Set.range ι → g p = 0 := by
    intro p hp
    have hp0 : p.2 ≠ n0 := by
      intro h
      exact hp ⟨p.1, Prod.ext rfl h.symm⟩
    simp [g, hp0]
  have hcomp : Summable (g ∘ ι) := by
    rw [show g ∘ ι = φ by funext m; simp [g, ι]]
    exact hφ
  exact (hinj.summable_iff hoff).1 hcomp

private theorem tsum_eq_of_first {a b : ℕ} (m0 : Fin a → ℕ) (φ : (Fin b → ℕ) → ℝ) :
    ∑' p : (Fin a → ℕ) × (Fin b → ℕ), (if p.1 = m0 then φ p.2 else (0 : ℝ)) =
      ∑' n, φ n := by
  classical
  let g : (Fin a → ℕ) × (Fin b → ℕ) → ℝ := fun p => if p.1 = m0 then φ p.2 else 0
  let ι : (Fin b → ℕ) → (Fin a → ℕ) × (Fin b → ℕ) := fun n => (m0, n)
  have hinj : Function.Injective ι := by
    intro n n' h
    simpa [ι] using congrArg Prod.snd h
  have hsup : Function.support g ⊆ Set.range ι := by
    intro p hp
    have hp' : g p ≠ 0 := by simpa [Function.mem_support] using hp
    have hp0 : p.1 = m0 := by
      by_contra h
      apply hp'
      simp [g, h]
    exact ⟨p.2, Prod.ext hp0.symm rfl⟩
  have heq := hinj.tsum_eq (f := g) hsup
  have hg : ∀ n, g (ι n) = φ n := by
    intro n
    simp [g, ι]
  calc
    ∑' p, g p = ∑' n, g (ι n) := heq.symm
    _ = ∑' n, φ n := tsum_congr hg

private theorem summable_of_first {a b : ℕ} (m0 : Fin a → ℕ) {φ : (Fin b → ℕ) → ℝ}
    (hφ : Summable φ) :
    Summable (fun p : (Fin a → ℕ) × (Fin b → ℕ) => if p.1 = m0 then φ p.2 else (0 : ℝ)) := by
  classical
  let g : (Fin a → ℕ) × (Fin b → ℕ) → ℝ := fun p => if p.1 = m0 then φ p.2 else 0
  let ι : (Fin b → ℕ) → (Fin a → ℕ) × (Fin b → ℕ) := fun n => (m0, n)
  have hinj : Function.Injective ι := by
    intro n n' h
    simpa [ι] using congrArg Prod.snd h
  have hoff : ∀ p, p ∉ Set.range ι → g p = 0 := by
    intro p hp
    have hp0 : p.1 ≠ m0 := by
      intro h
      exact hp ⟨p.2, Prod.ext h.symm rfl⟩
    simp [g, hp0]
  have hcomp : Summable (g ∘ ι) := by
    rw [show g ∘ ι = φ by funext n; simp [g, ι]]
    exact hφ
  exact (hinj.summable_iff hoff).1 hcomp

private theorem fastMonomial_endpointRight_of_right_zero {S : LayerSpec}
    (w : LayerBoundedPoint S) (ζ : ℂ) (m : Fin S.left.count → ℕ) :
    fastMonomial (layerEndpointRight S w ζ)
        (Fin.append m (0 : Fin S.right.count → ℕ)) =
      fastMonomial (Fin.append w.1 w.2.1) (Fin.append m (0 : Fin S.right.count → ℕ)) := by
  rw [fastMonomial_layerEndpointRight_eq]
  have hsum : ∑ i : Fin S.right.count, S.right.weight i *
      (Fin.append m (0 : Fin S.right.count → ℕ)) (Fin.natAdd S.left.count i) = 0 := by
    simpa [layerRightCharge] using
      (layerRightCharge_append_eq_zero_iff m (0 : Fin S.right.count → ℕ)).2 rfl
  rw [hsum, pow_zero, mul_one]

private theorem fastMonomial_endpointLeft_of_left_zero {S : LayerSpec}
    (w : LayerBoundedPoint S) (ζ : ℂ) (n : Fin S.right.count → ℕ) :
    fastMonomial (layerEndpointLeft S w ζ)
        (Fin.append (0 : Fin S.left.count → ℕ) n) =
      fastMonomial (Fin.append w.1 w.2.1) (Fin.append (0 : Fin S.left.count → ℕ) n) := by
  rw [fastMonomial_layerEndpointLeft_eq]
  have hsum : ∑ i : Fin S.left.count, S.left.weight i *
      (Fin.append (0 : Fin S.left.count → ℕ) n) (Fin.castAdd S.right.count i) = 0 := by
    simpa [layerLeftCharge] using
      (layerLeftCharge_append_eq_zero_iff (0 : Fin S.left.count → ℕ) n).2 rfl
  rw [hsum, pow_zero, mul_one]

private theorem not_chargeRetained_of_sides {S : LayerSpec} (K : ℕ)
    {m : Fin S.left.count → ℕ} {n : Fin S.right.count → ℕ}
    (hm : m ∉ boundedSideIndices S.left.count K)
    (hn : n ∉ boundedSideIndices S.right.count K) :
    ¬ chargeRetained S K (Fin.append m n) := by
  intro hret
  rcases hret with hL | hR
  · apply hm
    refine mem_boundedSideIndices ?_
    intro i
    simpa [Fin.append_left] using layerLeftCoordinate_le_of_charge_le hL i
  · apply hn
    refine mem_boundedSideIndices ?_
    intro i
    simpa [Fin.append_right] using layerRightCoordinate_le_of_charge_le hR i

private theorem append_zero_zero {S : LayerSpec} :
    Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ) =
      (0 : LayerFastIndex S) :=
  index_zero_of_fixedDegree (LayerTailRequest.right (0 : Fin S.right.count → ℕ))
    (by simp [layerTailFixedDegree, additiveFastDegree])

private theorem norm_retained_le_product {S : LayerSpec} (K : ℕ)
    (c : LayerFastIndex S → ℂ) (E : ComplexSpace (layerFastDimension S))
    (μ : LayerFastIndex S) :
    ‖(if chargeRetained S K μ then c μ * fastMonomial E μ else 0)‖ ≤
      ‖c μ * fastMonomial E μ‖ := by
  split_ifs with hret
  · exact le_rfl
  · simpa using norm_nonneg (c μ * fastMonomial E μ)

private theorem norm_rightChargedProduct_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius))
    {ζ : ℂ} {θ M : ℝ} (hθ : 0 ≤ θ) (hζ : ‖ζ‖ ≤ 1) (hM : 0 ≤ M)
    (c : LayerFastIndex S → ℂ) (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ)
    (hcoef : ‖c (Fin.append m n)‖ ≤ θ * M)
    (hcharge : 1 ≤ layerRightCharge S (Fin.append m n)) :
    ‖c (Fin.append m n) * fastMonomial (layerEndpointRight S w ζ) (Fin.append m n)‖ ≤
      θ * ‖ζ‖ * M * N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) := by
  have hmon := norm_layerEndpointRight_fastMonomial_le_radius B hw ζ (Fin.append m n)
  have hmon' : ‖fastMonomial (layerEndpointRight S w ζ) (Fin.append m n)‖ ≤
      N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) *
        ‖ζ‖ ^ layerRightCharge S (Fin.append m n) := by
    simpa [layerRightCharge, additiveFastDegree_append m n] using hmon
  have hζpow : ‖ζ‖ ^ layerRightCharge S (Fin.append m n) ≤ ‖ζ‖ :=
    norm_pow_le_norm_of_pos hcharge hζ
  calc
    ‖c (Fin.append m n) * fastMonomial (layerEndpointRight S w ζ) (Fin.append m n)‖
        ≤ ‖c (Fin.append m n)‖ *
          ‖fastMonomial (layerEndpointRight S w ζ) (Fin.append m n)‖ := norm_mul_le _ _
    _ ≤ (θ * M) * (N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) *
          ‖ζ‖ ^ layerRightCharge S (Fin.append m n)) :=
        mul_le_mul hcoef hmon' (norm_nonneg _) (mul_nonneg hθ hM)
    _ ≤ (θ * M) * (N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) * ‖ζ‖) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hθ hM)
        exact mul_le_mul_of_nonneg_left hζpow (pow_nonneg N.fast_positive.le _)
    _ = θ * ‖ζ‖ * M * N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) := by ring

private theorem norm_leftChargedProduct_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius))
    {ζ : ℂ} {θ M : ℝ} (hθ : 0 ≤ θ) (hζ : ‖ζ‖ ≤ 1) (hM : 0 ≤ M)
    (c : LayerFastIndex S → ℂ) (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ)
    (hcoef : ‖c (Fin.append m n)‖ ≤ θ * M)
    (hcharge : 1 ≤ layerLeftCharge S (Fin.append m n)) :
    ‖c (Fin.append m n) * fastMonomial (layerEndpointLeft S w ζ) (Fin.append m n)‖ ≤
      θ * ‖ζ‖ * M * N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) := by
  have hmon := norm_layerEndpointLeft_fastMonomial_le_radius B hw ζ (Fin.append m n)
  have hmon' : ‖fastMonomial (layerEndpointLeft S w ζ) (Fin.append m n)‖ ≤
      N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) *
        ‖ζ‖ ^ layerLeftCharge S (Fin.append m n) := by
    simpa [layerLeftCharge, additiveFastDegree_append m n] using hmon
  have hζpow : ‖ζ‖ ^ layerLeftCharge S (Fin.append m n) ≤ ‖ζ‖ :=
    norm_pow_le_norm_of_pos hcharge hζ
  calc
    ‖c (Fin.append m n) * fastMonomial (layerEndpointLeft S w ζ) (Fin.append m n)‖
        ≤ ‖c (Fin.append m n)‖ *
          ‖fastMonomial (layerEndpointLeft S w ζ) (Fin.append m n)‖ := norm_mul_le _ _
    _ ≤ (θ * M) * (N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) *
          ‖ζ‖ ^ layerLeftCharge S (Fin.append m n)) :=
        mul_le_mul hcoef hmon' (norm_nonneg _) (mul_nonneg hθ hM)
    _ ≤ (θ * M) * (N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) * ‖ζ‖) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hθ hM)
        exact mul_le_mul_of_nonneg_left hζpow (pow_nonneg N.fast_positive.le _)
    _ = θ * ‖ζ‖ * M * N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) := by ring

private theorem norm_pureRightProduct_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius))
    {ζ : ℂ} {θ M : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M)
    (c : LayerFastIndex S → ℂ) (m : Fin S.left.count → ℕ)
    (hm : m ≠ 0) (hcoef : ‖c (Fin.append m (0 : Fin S.right.count → ℕ))‖ ≤ θ * M) :
    ‖c (Fin.append m (0 : Fin S.right.count → ℕ)) *
        fastMonomial (layerEndpointRight S w ζ)
          (Fin.append m (0 : Fin S.right.count → ℕ))‖ ≤
      θ * (2 * B.amplitude / N.fastRadius) *
        (M * N.fastRadius ^ additiveFastDegree m) := by
  let ρA : ℝ := 2 * B.amplitude / N.fastRadius
  have hρ0 : 0 ≤ ρA := by
    dsimp [ρA]
    exact div_nonneg (mul_nonneg (by norm_num) B.amplitude_positive.le) N.fast_positive.le
  have hρ1 : ρA ≤ 1 := by simpa [ρA] using amplitude_ratio_le_one B
  have hρR : ρA * N.fastRadius = 2 * B.amplitude := by
    dsimp [ρA]
    exact div_mul_cancel₀ _ N.fast_positive.ne'
  have hdeg : 1 ≤ additiveFastDegree m := additiveFastDegree_pos_of_ne_zero hm
  have hdegApp : additiveFastDegree (Fin.append m (0 : Fin S.right.count → ℕ)) =
      additiveFastDegree m := by
    rw [additiveFastDegree_append]
    simp [additiveFastDegree]
  have hmon : ‖fastMonomial (Fin.append w.1 w.2.1)
      (Fin.append m (0 : Fin S.right.count → ℕ))‖ ≤
      (2 * B.amplitude) ^ additiveFastDegree m := by
    rw [← hdegApp]
    apply norm_fastMonomial_le_radius
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro k
      simpa [Fin.append_left] using (norm_le_pi_norm w.1 k).trans hw.1.le
    · intro k
      simpa [Fin.append_right] using (norm_le_pi_norm w.2.1 k).trans hw.2.1.le
  have hpow : (2 * B.amplitude) ^ additiveFastDegree m ≤
      ρA * N.fastRadius ^ additiveFastDegree m := by
    rw [← hρR, mul_pow]
    exact mul_le_mul_of_nonneg_right (ratio_pow_le_ratio hρ0 hρ1 hdeg)
      (pow_nonneg N.fast_positive.le _)
  rw [fastMonomial_endpointRight_of_right_zero]
  calc
    ‖c (Fin.append m (0 : Fin S.right.count → ℕ)) *
        fastMonomial (Fin.append w.1 w.2.1)
          (Fin.append m (0 : Fin S.right.count → ℕ))‖
        ≤ ‖c (Fin.append m (0 : Fin S.right.count → ℕ))‖ *
          ‖fastMonomial (Fin.append w.1 w.2.1)
            (Fin.append m (0 : Fin S.right.count → ℕ))‖ := norm_mul_le _ _
    _ ≤ (θ * M) * (2 * B.amplitude) ^ additiveFastDegree m :=
        mul_le_mul hcoef hmon (norm_nonneg _) (mul_nonneg hθ hM)
    _ ≤ (θ * M) * (ρA * N.fastRadius ^ additiveFastDegree m) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hθ hM)
    _ = θ * ρA * (M * N.fastRadius ^ additiveFastDegree m) := by ring
    _ = θ * (2 * B.amplitude / N.fastRadius) *
          (M * N.fastRadius ^ additiveFastDegree m) := by simp [ρA]

private theorem norm_pureLeftProduct_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius))
    {ζ : ℂ} {θ M : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M)
    (c : LayerFastIndex S → ℂ) (n : Fin S.right.count → ℕ)
    (hn : n ≠ 0) (hcoef : ‖c (Fin.append (0 : Fin S.left.count → ℕ) n)‖ ≤ θ * M) :
    ‖c (Fin.append (0 : Fin S.left.count → ℕ) n) *
        fastMonomial (layerEndpointLeft S w ζ)
          (Fin.append (0 : Fin S.left.count → ℕ) n)‖ ≤
      θ * (2 * B.amplitude / N.fastRadius) *
        (M * N.fastRadius ^ additiveFastDegree n) := by
  let ρA : ℝ := 2 * B.amplitude / N.fastRadius
  have hρ0 : 0 ≤ ρA := by
    dsimp [ρA]
    exact div_nonneg (mul_nonneg (by norm_num) B.amplitude_positive.le) N.fast_positive.le
  have hρ1 : ρA ≤ 1 := by simpa [ρA] using amplitude_ratio_le_one B
  have hρR : ρA * N.fastRadius = 2 * B.amplitude := by
    dsimp [ρA]
    exact div_mul_cancel₀ _ N.fast_positive.ne'
  have hdeg : 1 ≤ additiveFastDegree n := additiveFastDegree_pos_of_ne_zero hn
  have hdegApp : additiveFastDegree (Fin.append (0 : Fin S.left.count → ℕ) n) =
      additiveFastDegree n := by
    rw [additiveFastDegree_append]
    simp [additiveFastDegree]
  have hmon : ‖fastMonomial (Fin.append w.1 w.2.1)
      (Fin.append (0 : Fin S.left.count → ℕ) n)‖ ≤
      (2 * B.amplitude) ^ additiveFastDegree n := by
    rw [← hdegApp]
    apply norm_fastMonomial_le_radius
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro k
      simpa [Fin.append_left] using (norm_le_pi_norm w.1 k).trans hw.1.le
    · intro k
      simpa [Fin.append_right] using (norm_le_pi_norm w.2.1 k).trans hw.2.1.le
  have hpow : (2 * B.amplitude) ^ additiveFastDegree n ≤
      ρA * N.fastRadius ^ additiveFastDegree n := by
    rw [← hρR, mul_pow]
    exact mul_le_mul_of_nonneg_right (ratio_pow_le_ratio hρ0 hρ1 hdeg)
      (pow_nonneg N.fast_positive.le _)
  rw [fastMonomial_endpointLeft_of_left_zero]
  calc
    ‖c (Fin.append (0 : Fin S.left.count → ℕ) n) *
        fastMonomial (Fin.append w.1 w.2.1)
          (Fin.append (0 : Fin S.left.count → ℕ) n)‖
        ≤ ‖c (Fin.append (0 : Fin S.left.count → ℕ) n)‖ *
          ‖fastMonomial (Fin.append w.1 w.2.1)
            (Fin.append (0 : Fin S.left.count → ℕ) n)‖ := norm_mul_le _ _
    _ ≤ (θ * M) * (2 * B.amplitude) ^ additiveFastDegree n :=
        mul_le_mul hcoef hmon (norm_nonneg _) (mul_nonneg hθ hM)
    _ ≤ (θ * M) * (ρA * N.fastRadius ^ additiveFastDegree n) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hθ hM)
    _ = θ * ρA * (M * N.fastRadius ^ additiveFastDegree n) := by ring
    _ = θ * (2 * B.amplitude / N.fastRadius) *
          (M * N.fastRadius ^ additiveFastDegree n) := by simp [ρA]

private theorem norm_rightPair_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (K j : ℕ) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius))
    {ζ : ℂ} {θ : ℝ} (hθ : 0 ≤ θ) (hζ : ‖ζ‖ ≤ 1)
    (c : LayerFastIndex S → ℂ)
    (hc : ∀ (r : LayerTailRequest S) (ν : Fin r.dimension → ℕ),
      ‖c (r.index ν)‖ ≤ θ * N.majorant true r j ν)
    (hc0 : c (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) = 0)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ)
    (hret : chargeRetained S K (Fin.append m n)) :
    ‖c (Fin.append m n) * fastMonomial (layerEndpointRight S w ζ) (Fin.append m n)‖ ≤
      (if n = (0 : Fin S.right.count → ℕ) then
        θ * (2 * B.amplitude / N.fastRadius) *
          (N.majorant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j m *
            N.fastRadius ^ additiveFastDegree m) else 0) +
      (if n ∈ boundedSideIndices S.right.count K then
        θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n *
          (N.majorant true (LayerTailRequest.right n) j m *
            N.fastRadius ^ additiveFastDegree m) else 0) +
      (if m ∈ boundedSideIndices S.left.count K then
        θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m *
          (N.majorant true (LayerTailRequest.left m) j n *
            N.fastRadius ^ additiveFastDegree n) else 0) := by
  let A : ℝ := if n = (0 : Fin S.right.count → ℕ) then
      θ * (2 * B.amplitude / N.fastRadius) *
        (N.majorant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j m *
          N.fastRadius ^ additiveFastDegree m) else 0
  let rightIdx := boundedSideIndices S.right.count K
  let leftIdx := boundedSideIndices S.left.count K
  let Bv : ℝ := if n ∈ rightIdx then
      θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n *
        (N.majorant true (LayerTailRequest.right n) j m *
          N.fastRadius ^ additiveFastDegree m) else 0
  let Cv : ℝ := if m ∈ leftIdx then
      θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m *
        (N.majorant true (LayerTailRequest.left m) j n *
          N.fastRadius ^ additiveFastDegree n) else 0
  have hA0 : 0 ≤ A := by
    dsimp [A]
    split_ifs
    · exact mul_nonneg (mul_nonneg hθ (div_nonneg
          (mul_nonneg (by norm_num) B.amplitude_positive.le) N.fast_positive.le))
        (mul_nonneg (N.majorant_nonnegative true
          (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j m)
          (pow_nonneg N.fast_positive.le _))
    · exact le_rfl
  have hB0 : 0 ≤ Bv := by
    dsimp [Bv]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hθ (norm_nonneg _))
          (pow_nonneg N.fast_positive.le _))
        (mul_nonneg (N.majorant_nonnegative true (LayerTailRequest.right n) j m)
          (pow_nonneg N.fast_positive.le _))
    · exact le_rfl
  have hC0 : 0 ≤ Cv := by
    dsimp [Cv]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hθ (norm_nonneg _))
          (pow_nonneg N.fast_positive.le _))
        (mul_nonneg (N.majorant_nonnegative true (LayerTailRequest.left m) j n)
          (pow_nonneg N.fast_positive.le _))
    · exact le_rfl
  have hgoal : ‖c (Fin.append m n) * fastMonomial (layerEndpointRight S w ζ)
      (Fin.append m n)‖ ≤ A + Bv + Cv := by
    by_cases hn0 : n = (0 : Fin S.right.count → ℕ)
    · subst hn0
      by_cases hm0 : m = (0 : Fin S.left.count → ℕ)
      · subst hm0
        rw [hc0, zero_mul, norm_zero]
        linarith
      · have hM0 : 0 ≤ N.majorant true
            (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j m :=
          N.majorant_nonnegative _ _ _ _
        have hcoef := hc (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) m
        have hprod := norm_pureRightProduct_le (ζ := ζ) B hw hθ hM0 c m hm0 hcoef
        have hAeq : A = θ * (2 * B.amplitude / N.fastRadius) *
            (N.majorant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j m *
              N.fastRadius ^ additiveFastDegree m) := by
          simp [A]
        calc
          ‖c (Fin.append m (0 : Fin S.right.count → ℕ)) *
              fastMonomial (layerEndpointRight S w ζ)
                (Fin.append m (0 : Fin S.right.count → ℕ))‖ ≤
              θ * (2 * B.amplitude / N.fastRadius) *
                (N.majorant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j m *
                  N.fastRadius ^ additiveFastDegree m) := hprod
          _ = A := by rw [← hAeq]
          _ ≤ A + Bv + Cv := by linarith [hB0, hC0]
    · by_cases hnmem : n ∈ rightIdx
      · have hcharge : 1 ≤ layerRightCharge S (Fin.append m n) :=
          Nat.one_le_iff_ne_zero.mpr
            (fun hzero => hn0 ((layerRightCharge_append_eq_zero_iff m n).1 hzero))
        have hM0 : 0 ≤ N.majorant true (LayerTailRequest.right n) j m :=
          N.majorant_nonnegative _ _ _ _
        have hcoef := hc (LayerTailRequest.right n) m
        have hprod := norm_rightChargedProduct_le B hw hθ hζ hM0 c m n hcoef hcharge
        have hBeq : Bv = θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n *
            (N.majorant true (LayerTailRequest.right n) j m *
              N.fastRadius ^ additiveFastDegree m) := by
          simp [Bv, hnmem]
        have hre : θ * ‖ζ‖ * N.majorant true (LayerTailRequest.right n) j m *
            N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) =
            θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n *
              (N.majorant true (LayerTailRequest.right n) j m *
                N.fastRadius ^ additiveFastDegree m) := by
          rw [pow_add]
          ring
        calc
          ‖c (Fin.append m n) * fastMonomial (layerEndpointRight S w ζ) (Fin.append m n)‖ ≤
              θ * ‖ζ‖ * N.majorant true (LayerTailRequest.right n) j m *
                N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) := hprod
          _ = Bv := by rw [hre, ← hBeq]
          _ ≤ A + Bv + Cv := by linarith [hA0, hC0]
      · by_cases hmmem : m ∈ leftIdx
        · have hcharge : 1 ≤ layerRightCharge S (Fin.append m n) :=
            Nat.one_le_iff_ne_zero.mpr
              (fun hzero => hn0 ((layerRightCharge_append_eq_zero_iff m n).1 hzero))
          have hM0 : 0 ≤ N.majorant true (LayerTailRequest.left m) j n :=
            N.majorant_nonnegative _ _ _ _
          have hcoef := hc (LayerTailRequest.left m) n
          have hprod := norm_rightChargedProduct_le B hw hθ hζ hM0 c m n hcoef hcharge
          have hCeq : Cv = θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m *
              (N.majorant true (LayerTailRequest.left m) j n *
                N.fastRadius ^ additiveFastDegree n) := by
            simp [Cv, hmmem]
          have hre : θ * ‖ζ‖ * N.majorant true (LayerTailRequest.left m) j n *
              N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) =
              θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m *
                (N.majorant true (LayerTailRequest.left m) j n *
                  N.fastRadius ^ additiveFastDegree n) := by
            rw [pow_add]
            ring
          calc
            ‖c (Fin.append m n) * fastMonomial (layerEndpointRight S w ζ) (Fin.append m n)‖ ≤
                θ * ‖ζ‖ * N.majorant true (LayerTailRequest.left m) j n *
                  N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) := hprod
            _ = Cv := by rw [hre, ← hCeq]
            _ ≤ A + Bv + Cv := by linarith [hA0, hB0]
        · exact absurd hret (not_chargeRetained_of_sides K hmmem hnmem)
  simpa [A, Bv, Cv, rightIdx, leftIdx] using hgoal

private theorem norm_leftPair_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (K j : ℕ) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius))
    {ζ : ℂ} {θ : ℝ} (hθ : 0 ≤ θ) (hζ : ‖ζ‖ ≤ 1)
    (c : LayerFastIndex S → ℂ)
    (hc : ∀ (r : LayerTailRequest S) (ν : Fin r.dimension → ℕ),
      ‖c (r.index ν)‖ ≤ θ * N.majorant true r j ν)
    (hc0 : c (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) = 0)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ)
    (hret : chargeRetained S K (Fin.append m n)) :
    ‖c (Fin.append m n) * fastMonomial (layerEndpointLeft S w ζ) (Fin.append m n)‖ ≤
      (if m = (0 : Fin S.left.count → ℕ) then
        θ * (2 * B.amplitude / N.fastRadius) *
          (N.majorant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j n *
            N.fastRadius ^ additiveFastDegree n) else 0) +
      (if m ∈ boundedSideIndices S.left.count K then
        θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m *
          (N.majorant true (LayerTailRequest.left m) j n *
            N.fastRadius ^ additiveFastDegree n) else 0) +
      (if n ∈ boundedSideIndices S.right.count K then
        θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n *
          (N.majorant true (LayerTailRequest.right n) j m *
            N.fastRadius ^ additiveFastDegree m) else 0) := by
  let A : ℝ := if m = (0 : Fin S.left.count → ℕ) then
      θ * (2 * B.amplitude / N.fastRadius) *
        (N.majorant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j n *
          N.fastRadius ^ additiveFastDegree n) else 0
  let leftIdx := boundedSideIndices S.left.count K
  let rightIdx := boundedSideIndices S.right.count K
  let Bv : ℝ := if m ∈ leftIdx then
      θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m *
        (N.majorant true (LayerTailRequest.left m) j n *
          N.fastRadius ^ additiveFastDegree n) else 0
  let Cv : ℝ := if n ∈ rightIdx then
      θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n *
        (N.majorant true (LayerTailRequest.right n) j m *
          N.fastRadius ^ additiveFastDegree m) else 0
  have hA0 : 0 ≤ A := by
    dsimp [A]
    split_ifs
    · exact mul_nonneg (mul_nonneg hθ (div_nonneg
          (mul_nonneg (by norm_num) B.amplitude_positive.le) N.fast_positive.le))
        (mul_nonneg (N.majorant_nonnegative true
          (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j n)
          (pow_nonneg N.fast_positive.le _))
    · exact le_rfl
  have hB0 : 0 ≤ Bv := by
    dsimp [Bv]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hθ (norm_nonneg _))
          (pow_nonneg N.fast_positive.le _))
        (mul_nonneg (N.majorant_nonnegative true (LayerTailRequest.left m) j n)
          (pow_nonneg N.fast_positive.le _))
    · exact le_rfl
  have hC0 : 0 ≤ Cv := by
    dsimp [Cv]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hθ (norm_nonneg _))
          (pow_nonneg N.fast_positive.le _))
        (mul_nonneg (N.majorant_nonnegative true (LayerTailRequest.right n) j m)
          (pow_nonneg N.fast_positive.le _))
    · exact le_rfl
  have hgoal : ‖c (Fin.append m n) * fastMonomial (layerEndpointLeft S w ζ)
      (Fin.append m n)‖ ≤ A + Bv + Cv := by
    by_cases hm0 : m = (0 : Fin S.left.count → ℕ)
    · subst hm0
      by_cases hn0 : n = (0 : Fin S.right.count → ℕ)
      · subst hn0
        rw [hc0, zero_mul, norm_zero]
        linarith
      · have hM0 : 0 ≤ N.majorant true
            (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j n :=
          N.majorant_nonnegative _ _ _ _
        have hcoef := hc (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) n
        have hprod := norm_pureLeftProduct_le (ζ := ζ) B hw hθ hM0 c n hn0 hcoef
        have hAeq : A = θ * (2 * B.amplitude / N.fastRadius) *
            (N.majorant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j n *
              N.fastRadius ^ additiveFastDegree n) := by
          simp [A]
        calc
          ‖c (Fin.append (0 : Fin S.left.count → ℕ) n) *
              fastMonomial (layerEndpointLeft S w ζ)
                (Fin.append (0 : Fin S.left.count → ℕ) n)‖ ≤
              θ * (2 * B.amplitude / N.fastRadius) *
                (N.majorant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j n *
                  N.fastRadius ^ additiveFastDegree n) := hprod
          _ = A := by rw [← hAeq]
          _ ≤ A + Bv + Cv := by linarith [hB0, hC0]
    · by_cases hmmem : m ∈ leftIdx
      · have hcharge : 1 ≤ layerLeftCharge S (Fin.append m n) :=
          Nat.one_le_iff_ne_zero.mpr
            (fun hzero => hm0 ((layerLeftCharge_append_eq_zero_iff m n).1 hzero))
        have hM0 : 0 ≤ N.majorant true (LayerTailRequest.left m) j n :=
          N.majorant_nonnegative _ _ _ _
        have hcoef := hc (LayerTailRequest.left m) n
        have hprod := norm_leftChargedProduct_le B hw hθ hζ hM0 c m n hcoef hcharge
        have hBeq : Bv = θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m *
            (N.majorant true (LayerTailRequest.left m) j n *
              N.fastRadius ^ additiveFastDegree n) := by
          simp [Bv, hmmem]
        have hre : θ * ‖ζ‖ * N.majorant true (LayerTailRequest.left m) j n *
            N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) =
            θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m *
              (N.majorant true (LayerTailRequest.left m) j n *
                N.fastRadius ^ additiveFastDegree n) := by
          rw [pow_add]
          ring
        calc
          ‖c (Fin.append m n) * fastMonomial (layerEndpointLeft S w ζ) (Fin.append m n)‖ ≤
              θ * ‖ζ‖ * N.majorant true (LayerTailRequest.left m) j n *
                N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) := hprod
          _ = Bv := by rw [hre, ← hBeq]
          _ ≤ A + Bv + Cv := by linarith [hA0, hC0]
      · by_cases hnmem : n ∈ rightIdx
        · have hcharge : 1 ≤ layerLeftCharge S (Fin.append m n) :=
            Nat.one_le_iff_ne_zero.mpr
              (fun hzero => hm0 ((layerLeftCharge_append_eq_zero_iff m n).1 hzero))
          have hM0 : 0 ≤ N.majorant true (LayerTailRequest.right n) j m :=
            N.majorant_nonnegative _ _ _ _
          have hcoef := hc (LayerTailRequest.right n) m
          have hprod := norm_leftChargedProduct_le B hw hθ hζ hM0 c m n hcoef hcharge
          have hCeq : Cv = θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n *
              (N.majorant true (LayerTailRequest.right n) j m *
                N.fastRadius ^ additiveFastDegree m) := by
            simp [Cv, hnmem]
          have hre : θ * ‖ζ‖ * N.majorant true (LayerTailRequest.right n) j m *
              N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) =
              θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n *
                (N.majorant true (LayerTailRequest.right n) j m *
                  N.fastRadius ^ additiveFastDegree m) := by
            rw [pow_add]
            ring
          calc
            ‖c (Fin.append m n) * fastMonomial (layerEndpointLeft S w ζ) (Fin.append m n)‖ ≤
                θ * ‖ζ‖ * N.majorant true (LayerTailRequest.right n) j m *
                  N.fastRadius ^ (additiveFastDegree m + additiveFastDegree n) := hprod
            _ = Cv := by rw [hre, ← hCeq]
            _ ≤ A + Bv + Cv := by linarith [hA0, hB0]
        · exact absurd hret (not_chargeRetained_of_sides K hmmem hnmem)
  simpa [A, Bv, Cv, leftIdx, rightIdx] using hgoal

set_option maxHeartbeats 4000000 in
private theorem norm_endpointRight_inner_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (K j : ℕ) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius))
    {ζ : ℂ} {θ : ℝ} (hθ : 0 ≤ θ) (hζ : ‖ζ‖ ≤ 1)
    (c : LayerFastIndex S → ℂ)
    (hc : ∀ (r : LayerTailRequest S) (ν : Fin r.dimension → ℕ),
      ‖c (r.index ν)‖ ≤ θ * N.majorant true r j ν)
    (hc0 : c (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) = 0) :
    Summable (fun μ : LayerFastIndex S =>
      if chargeRetained S K μ then
        c μ * fastMonomial (layerEndpointRight S w ζ) μ else 0) ∧
    ‖∑' μ : LayerFastIndex S, if chargeRetained S K μ then
        c μ * fastMonomial (layerEndpointRight S w ζ) μ else 0‖ ≤
      θ * (2 * B.amplitude / N.fastRadius) *
        (N.constant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) ^ (j + 1) *
          (j.factorial : ℝ)) +
      θ * ‖ζ‖ * (
        (∑ m ∈ boundedSideIndices S.left.count K, N.fastRadius ^ additiveFastDegree m *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
        (∑ n ∈ boundedSideIndices S.right.count K, N.fastRadius ^ additiveFastDegree n *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)))) := by
  let ρA : ℝ := 2 * B.amplitude / N.fastRadius
  let rightIdx := boundedSideIndices S.right.count K
  let leftIdx := boundedSideIndices S.left.count K
  let term : LayerFastIndex S → ℂ := fun μ =>
    if chargeRetained S K μ then c μ * fastMonomial (layerEndpointRight S w ζ) μ else 0
  let pureCoeff : (Fin S.left.count → ℕ) → ℝ := fun m =>
    θ * ρA * (N.majorant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j m *
      N.fastRadius ^ additiveFastDegree m)
  let rightCoeff : (Fin S.right.count → ℕ) → (Fin S.left.count → ℕ) → ℝ := fun n m =>
    (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n) *
      (N.majorant true (LayerTailRequest.right n) j m * N.fastRadius ^ additiveFastDegree m)
  let leftCoeff : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ := fun m n =>
    (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m) *
      (N.majorant true (LayerTailRequest.left m) j n * N.fastRadius ^ additiveFastDegree n)
  let g0 : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
    if p.2 = (0 : Fin S.right.count → ℕ) then pureCoeff p.1 else 0
  let gR : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
    ∑ n ∈ rightIdx, if p.2 = n then rightCoeff n p.1 else 0
  let gL : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
    ∑ m ∈ leftIdx, if p.1 = m then leftCoeff m p.2 else 0
  let bound : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
    g0 p + gR p + gL p
  have hρ0 : 0 ≤ ρA := by
    dsimp [ρA]
    exact div_nonneg (mul_nonneg (by norm_num) B.amplitude_positive.le) N.fast_positive.le
  have hpure0 : ∀ m, 0 ≤ pureCoeff m := by
    intro m
    dsimp [pureCoeff]
    exact mul_nonneg (mul_nonneg hθ hρ0)
      (mul_nonneg (N.majorant_nonnegative true
        (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j m)
        (pow_nonneg N.fast_positive.le _))
  have hright0 : ∀ n m, 0 ≤ rightCoeff n m := by
    intro n m
    dsimp [rightCoeff]
    exact mul_nonneg (mul_nonneg (mul_nonneg hθ (norm_nonneg _))
        (pow_nonneg N.fast_positive.le _))
      (mul_nonneg (N.majorant_nonnegative true (LayerTailRequest.right n) j m)
        (pow_nonneg N.fast_positive.le _))
  have hleft0 : ∀ m n, 0 ≤ leftCoeff m n := by
    intro m n
    dsimp [leftCoeff]
    exact mul_nonneg (mul_nonneg (mul_nonneg hθ (norm_nonneg _))
        (pow_nonneg N.fast_positive.le _))
      (mul_nonneg (N.majorant_nonnegative true (LayerTailRequest.left m) j n)
        (pow_nonneg N.fast_positive.le _))
  have hg00 : ∀ p, 0 ≤ g0 p := by
    intro p
    dsimp [g0]
    split_ifs
    · exact hpure0 p.1
    · exact le_rfl
  have hgR0 : ∀ p, 0 ≤ gR p := by
    intro p
    dsimp [gR]
    exact Finset.sum_nonneg fun n _ => by
      split_ifs
      · exact hright0 n p.1
      · exact le_rfl
  have hgL0 : ∀ p, 0 ≤ gL p := by
    intro p
    dsimp [gL]
    exact Finset.sum_nonneg fun m _ => by
      split_ifs
      · exact hleft0 m p.2
      · exact le_rfl
  have hbound0 : ∀ p, 0 ≤ bound p := by
    intro p
    dsimp [bound]
    exact add_nonneg (add_nonneg (hg00 p) (hgR0 p)) (hgL0 p)
  have hpieceR : ∀ p, gR p =
      if p.2 ∈ rightIdx then rightCoeff p.2 p.1 else 0 := by
    intro p
    simp only [gR]
    exact Finset.sum_ite_eq rightIdx p.2 (fun n => rightCoeff n p.1)
  have hpieceL : ∀ p, gL p =
      if p.1 ∈ leftIdx then leftCoeff p.1 p.2 else 0 := by
    intro p
    simp only [gL]
    exact Finset.sum_ite_eq leftIdx p.1 (fun m => leftCoeff m p.2)
  have hpoint : ∀ p, ‖term (Fin.append p.1 p.2)‖ ≤ bound p := by
    intro p
    by_cases hret : chargeRetained S K (Fin.append p.1 p.2)
    · have hprod := norm_rightPair_le B K j hw hθ hζ c hc hc0 p.1 p.2 hret
      have hcut := norm_retained_le_product K c (layerEndpointRight S w ζ)
        (Fin.append p.1 p.2)
      have hboundEq : bound p =
          (if p.2 = (0 : Fin S.right.count → ℕ) then
            θ * (2 * B.amplitude / N.fastRadius) *
              (N.majorant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j p.1 *
                N.fastRadius ^ additiveFastDegree p.1) else 0) +
          (if p.2 ∈ boundedSideIndices S.right.count K then
            θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree p.2 *
              (N.majorant true (LayerTailRequest.right p.2) j p.1 *
                N.fastRadius ^ additiveFastDegree p.1) else 0) +
          (if p.1 ∈ boundedSideIndices S.left.count K then
            θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree p.1 *
              (N.majorant true (LayerTailRequest.left p.1) j p.2 *
                N.fastRadius ^ additiveFastDegree p.2) else 0) := by
        simp only [bound, g0, pureCoeff, ρA, hpieceR p, hpieceL p, rightIdx, leftIdx,
          rightCoeff, leftCoeff]
      calc
        ‖term (Fin.append p.1 p.2)‖ ≤
            ‖c (Fin.append p.1 p.2) *
              fastMonomial (layerEndpointRight S w ζ) (Fin.append p.1 p.2)‖ := by
          simpa [term] using hcut
        _ ≤ bound p := by
          rw [hboundEq]
          exact hprod
    · have hzero : term (Fin.append p.1 p.2) = 0 := by
        simp only [term]
        rw [ite_eq_right hret]
      rw [hzero, norm_zero]
      exact hbound0 p
  have hsum0φ : Summable pureCoeff :=
    (N.summable true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j).mul_left (θ * ρA)
  have hg0 : Summable g0 := summable_of_second (0 : Fin S.right.count → ℕ) hsum0φ
  have hlineR : ∀ n ∈ rightIdx, Summable
      (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
        if p.2 = n then rightCoeff n p.1 else 0) := by
    intro n hn
    exact summable_of_second n
      ((N.summable true (LayerTailRequest.right n) j).mul_left
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n))
  have hlineL : ∀ m ∈ leftIdx, Summable
      (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
        if p.1 = m then leftCoeff m p.2 else 0) := by
    intro m hm
    exact summable_of_first m
      ((N.summable true (LayerTailRequest.left m) j).mul_left
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m))
  have hgR : Summable gR := summable_sum hlineR
  have hgL : Summable gL := summable_sum hlineL
  have hbound : Summable bound := (hg0.add hgR).add hgL
  have hnormP : Summable
      (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
        ‖term (Fin.append p.1 p.2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hbound
  have hnorm : Summable (fun μ : LayerFastIndex S => ‖term μ‖) := by
    change Summable (fun μ : Fin (S.left.count + S.right.count) → ℕ => ‖term μ‖)
    exact ((Fin.appendEquiv S.left.count S.right.count).summable_iff
      (f := fun μ => ‖term μ‖)).mp hnormP
  have hterm : Summable term := Summable.of_norm hnorm
  have htsum0 : ∑' p, g0 p =
      (θ * ρA) * ∑' m, N.majorant true
        (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j m *
          N.fastRadius ^ additiveFastDegree m := by
    have hsumφ : ∑' p, g0 p = ∑' m, pureCoeff m := by
      rw [show g0 = fun p =>
          if p.2 = (0 : Fin S.right.count → ℕ) then pureCoeff p.1 else 0 from rfl]
      exact tsum_eq_of_second (0 : Fin S.right.count → ℕ) pureCoeff
    have hmul : ∑' m, pureCoeff m =
        (θ * ρA) * ∑' (m : Fin S.left.count → ℕ),
          N.majorant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j m *
            N.fastRadius ^ additiveFastDegree m := by
      have hφ : pureCoeff = fun m : Fin S.left.count → ℕ =>
          (θ * ρA) *
            (N.majorant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j m *
              N.fastRadius ^ additiveFastDegree m) := by
        funext m
        rfl
      rw [hφ, tsum_mul_left]
    exact hsumφ.trans hmul
  have hge0 : ∑' p, g0 p ≤ θ * ρA *
      (N.constant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) ^ (j + 1) *
        (j.factorial : ℝ)) := by
    rw [htsum0]
    exact mul_le_mul_of_nonneg_left
      (N.gevrey true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) j) (mul_nonneg hθ hρ0)
  have htsumR : ∑' p, gR p =
      ∑ n ∈ rightIdx, ∑' m, rightCoeff n m := by
    have hfun : gR = fun p => ∑ n ∈ rightIdx,
        if p.2 = n then rightCoeff n p.1 else 0 := rfl
    rw [hfun]
    refine (Summable.tsum_finsetSum
      (f := fun n (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)) =>
        if p.2 = n then rightCoeff n p.1 else (0 : ℝ)) hlineR).trans ?_
    refine Finset.sum_congr rfl ?_
    intro n _hn
    exact tsum_eq_of_second n (rightCoeff n)
  have hgeR : ∑' p, gR p ≤ θ * ‖ζ‖ * ∑ n ∈ rightIdx,
      N.fastRadius ^ additiveFastDegree n *
        (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)) := by
    rw [htsumR]
    have htermle : ∀ n ∈ rightIdx, ∑' m, rightCoeff n m ≤
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n) *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)) := by
      intro n hn
      have hsplit : ∑' (m : Fin S.left.count → ℕ), rightCoeff n m =
          (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n) *
            ∑' (m : Fin S.left.count → ℕ),
              N.majorant true (LayerTailRequest.right n) j m *
                N.fastRadius ^ additiveFastDegree m := by
        have hφ : rightCoeff n = fun m : Fin S.left.count → ℕ =>
            (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n) *
              (N.majorant true (LayerTailRequest.right n) j m *
                N.fastRadius ^ additiveFastDegree m) := by
          funext m
          rfl
        rw [hφ, tsum_mul_left]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (N.gevrey true (LayerTailRequest.right n) j)
        (mul_nonneg (mul_nonneg hθ (norm_nonneg _)) (pow_nonneg N.fast_positive.le _))
    have hsumle := Finset.sum_le_sum htermle
    have hrewrite : ∀ n ∈ rightIdx,
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n) *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)) =
        θ * ‖ζ‖ * (N.fastRadius ^ additiveFastDegree n *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ))) := by
      intro n hn
      ring
    rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum] at hsumle
    exact hsumle
  have htsumL : ∑' p, gL p =
      ∑ m ∈ leftIdx, ∑' n, leftCoeff m n := by
    have hfun : gL = fun p => ∑ m ∈ leftIdx,
        if p.1 = m then leftCoeff m p.2 else 0 := rfl
    rw [hfun]
    refine (Summable.tsum_finsetSum
      (f := fun m (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)) =>
        if p.1 = m then leftCoeff m p.2 else (0 : ℝ)) hlineL).trans ?_
    refine Finset.sum_congr rfl ?_
    intro m _hm
    exact tsum_eq_of_first m (leftCoeff m)
  have hgeL : ∑' p, gL p ≤ θ * ‖ζ‖ * ∑ m ∈ leftIdx,
      N.fastRadius ^ additiveFastDegree m *
        (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ)) := by
    rw [htsumL]
    have htermle : ∀ m ∈ leftIdx, ∑' n, leftCoeff m n ≤
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m) *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ)) := by
      intro m hm
      have hsplit : ∑' (n : Fin S.right.count → ℕ), leftCoeff m n =
          (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m) *
            ∑' (n : Fin S.right.count → ℕ),
              N.majorant true (LayerTailRequest.left m) j n *
                N.fastRadius ^ additiveFastDegree n := by
        have hφ : leftCoeff m = fun n : Fin S.right.count → ℕ =>
            (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m) *
              (N.majorant true (LayerTailRequest.left m) j n *
                N.fastRadius ^ additiveFastDegree n) := by
          funext n
          rfl
        rw [hφ, tsum_mul_left]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (N.gevrey true (LayerTailRequest.left m) j)
        (mul_nonneg (mul_nonneg hθ (norm_nonneg _)) (pow_nonneg N.fast_positive.le _))
    have hsumle := Finset.sum_le_sum htermle
    have hrewrite : ∀ m ∈ leftIdx,
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m) *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ)) =
        θ * ‖ζ‖ * (N.fastRadius ^ additiveFastDegree m *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) := by
      intro m hm
      ring
    rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum] at hsumle
    exact hsumle
  have htsumBound : ∑' p, bound p = (∑' p, g0 p) + (∑' p, gR p) + ∑' p, gL p := by
    have hfun : bound = fun p => (g0 p + gR p) + gL p := by
      funext p
      simp [bound]
    rw [hfun, (hg0.add hgR).tsum_add hgL, hg0.tsum_add hgR]
  have hnormEq : ∑' μ, ‖term μ‖ =
      ∑' (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)),
        ‖term (Fin.append p.1 p.2)‖ :=
    tsum_layerIndex_eq_tsum_sidePair (fun μ => ‖term μ‖)
  have hnormLe : ∑' μ, ‖term μ‖ ≤ ∑' p, bound p := by
    rw [hnormEq]
    exact hnormP.tsum_le_tsum hpoint hbound
  refine ⟨?_, ?_⟩
  · simpa [term] using hterm
  · calc
      ‖∑' μ, term μ‖ ≤ ∑' μ, ‖term μ‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' p, bound p := hnormLe
      _ = (∑' p, g0 p) + (∑' p, gR p) + ∑' p, gL p := htsumBound
      _ ≤ θ * ρA * (N.constant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) ^
            (j + 1) * (j.factorial : ℝ)) +
          (θ * ‖ζ‖ * ∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
            (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ))) +
          (θ * ‖ζ‖ * ∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
            (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) := by
        exact add_le_add (add_le_add hge0 hgeR) hgeL
      _ = θ * (2 * B.amplitude / N.fastRadius) *
            (N.constant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) ^ (j + 1) *
              (j.factorial : ℝ)) +
          θ * ‖ζ‖ * (
            (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
              (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
            (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
              (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)))) := by
        simp only [ρA, leftIdx, rightIdx]
        ring

set_option maxHeartbeats 4000000 in
private theorem norm_endpointLeft_inner_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (K j : ℕ) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius))
    {ζ : ℂ} {θ : ℝ} (hθ : 0 ≤ θ) (hζ : ‖ζ‖ ≤ 1)
    (c : LayerFastIndex S → ℂ)
    (hc : ∀ (r : LayerTailRequest S) (ν : Fin r.dimension → ℕ),
      ‖c (r.index ν)‖ ≤ θ * N.majorant true r j ν)
    (hc0 : c (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) = 0) :
    Summable (fun μ : LayerFastIndex S =>
      if chargeRetained S K μ then
        c μ * fastMonomial (layerEndpointLeft S w ζ) μ else 0) ∧
    ‖∑' μ : LayerFastIndex S, if chargeRetained S K μ then
        c μ * fastMonomial (layerEndpointLeft S w ζ) μ else 0‖ ≤
      θ * (2 * B.amplitude / N.fastRadius) *
        (N.constant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) ^ (j + 1) *
          (j.factorial : ℝ)) +
      θ * ‖ζ‖ * (
        (∑ m ∈ boundedSideIndices S.left.count K, N.fastRadius ^ additiveFastDegree m *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
        (∑ n ∈ boundedSideIndices S.right.count K, N.fastRadius ^ additiveFastDegree n *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)))) := by
  let ρA : ℝ := 2 * B.amplitude / N.fastRadius
  let rightIdx := boundedSideIndices S.right.count K
  let leftIdx := boundedSideIndices S.left.count K
  let term : LayerFastIndex S → ℂ := fun μ =>
    if chargeRetained S K μ then c μ * fastMonomial (layerEndpointLeft S w ζ) μ else 0
  let pureCoeff : (Fin S.right.count → ℕ) → ℝ := fun n =>
    θ * ρA * (N.majorant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j n *
      N.fastRadius ^ additiveFastDegree n)
  let rightCoeff : (Fin S.right.count → ℕ) → (Fin S.left.count → ℕ) → ℝ := fun n m =>
    (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n) *
      (N.majorant true (LayerTailRequest.right n) j m * N.fastRadius ^ additiveFastDegree m)
  let leftCoeff : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ := fun m n =>
    (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m) *
      (N.majorant true (LayerTailRequest.left m) j n * N.fastRadius ^ additiveFastDegree n)
  let g0 : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
    if p.1 = (0 : Fin S.left.count → ℕ) then pureCoeff p.2 else 0
  let gR : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
    ∑ n ∈ rightIdx, if p.2 = n then rightCoeff n p.1 else 0
  let gL : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
    ∑ m ∈ leftIdx, if p.1 = m then leftCoeff m p.2 else 0
  let bound : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
    g0 p + gR p + gL p
  have hρ0 : 0 ≤ ρA := by
    dsimp [ρA]
    exact div_nonneg (mul_nonneg (by norm_num) B.amplitude_positive.le) N.fast_positive.le
  have hpure0 : ∀ n, 0 ≤ pureCoeff n := by
    intro n
    dsimp [pureCoeff]
    exact mul_nonneg (mul_nonneg hθ hρ0)
      (mul_nonneg (N.majorant_nonnegative true
        (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j n)
        (pow_nonneg N.fast_positive.le _))
  have hright0 : ∀ n m, 0 ≤ rightCoeff n m := by
    intro n m
    dsimp [rightCoeff]
    exact mul_nonneg (mul_nonneg (mul_nonneg hθ (norm_nonneg _))
        (pow_nonneg N.fast_positive.le _))
      (mul_nonneg (N.majorant_nonnegative true (LayerTailRequest.right n) j m)
        (pow_nonneg N.fast_positive.le _))
  have hleft0 : ∀ m n, 0 ≤ leftCoeff m n := by
    intro m n
    dsimp [leftCoeff]
    exact mul_nonneg (mul_nonneg (mul_nonneg hθ (norm_nonneg _))
        (pow_nonneg N.fast_positive.le _))
      (mul_nonneg (N.majorant_nonnegative true (LayerTailRequest.left m) j n)
        (pow_nonneg N.fast_positive.le _))
  have hg00 : ∀ p, 0 ≤ g0 p := by
    intro p
    dsimp [g0]
    split_ifs
    · exact hpure0 p.2
    · exact le_rfl
  have hgR0 : ∀ p, 0 ≤ gR p := by
    intro p
    dsimp [gR]
    exact Finset.sum_nonneg fun n _ => by
      split_ifs
      · exact hright0 n p.1
      · exact le_rfl
  have hgL0 : ∀ p, 0 ≤ gL p := by
    intro p
    dsimp [gL]
    exact Finset.sum_nonneg fun m _ => by
      split_ifs
      · exact hleft0 m p.2
      · exact le_rfl
  have hbound0 : ∀ p, 0 ≤ bound p := by
    intro p
    dsimp [bound]
    exact add_nonneg (add_nonneg (hg00 p) (hgR0 p)) (hgL0 p)
  have hpieceR : ∀ p, gR p =
      if p.2 ∈ rightIdx then rightCoeff p.2 p.1 else 0 := by
    intro p
    simp only [gR]
    exact Finset.sum_ite_eq rightIdx p.2 (fun n => rightCoeff n p.1)
  have hpieceL : ∀ p, gL p =
      if p.1 ∈ leftIdx then leftCoeff p.1 p.2 else 0 := by
    intro p
    simp only [gL]
    exact Finset.sum_ite_eq leftIdx p.1 (fun m => leftCoeff m p.2)
  have hpoint : ∀ p, ‖term (Fin.append p.1 p.2)‖ ≤ bound p := by
    intro p
    by_cases hret : chargeRetained S K (Fin.append p.1 p.2)
    · have hprod := norm_leftPair_le B K j hw hθ hζ c hc hc0 p.1 p.2 hret
      have hcut := norm_retained_le_product K c (layerEndpointLeft S w ζ)
        (Fin.append p.1 p.2)
      have hboundEq : bound p =
          (if p.1 = (0 : Fin S.left.count → ℕ) then
            θ * (2 * B.amplitude / N.fastRadius) *
              (N.majorant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j p.2 *
                N.fastRadius ^ additiveFastDegree p.2) else 0) +
          (if p.1 ∈ boundedSideIndices S.left.count K then
            θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree p.1 *
              (N.majorant true (LayerTailRequest.left p.1) j p.2 *
                N.fastRadius ^ additiveFastDegree p.2) else 0) +
          (if p.2 ∈ boundedSideIndices S.right.count K then
            θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree p.2 *
              (N.majorant true (LayerTailRequest.right p.2) j p.1 *
                N.fastRadius ^ additiveFastDegree p.1) else 0) := by
        simp only [bound, g0, pureCoeff, ρA, hpieceR p, hpieceL p, rightIdx, leftIdx,
          rightCoeff, leftCoeff]
        ring
      calc
        ‖term (Fin.append p.1 p.2)‖ ≤
            ‖c (Fin.append p.1 p.2) *
              fastMonomial (layerEndpointLeft S w ζ) (Fin.append p.1 p.2)‖ := by
          simpa [term] using hcut
        _ ≤ bound p := by
          rw [hboundEq]
          exact hprod
    · have hzero : term (Fin.append p.1 p.2) = 0 := by
        simp only [term]
        rw [ite_eq_right hret]
      rw [hzero, norm_zero]
      exact hbound0 p
  have hsum0φ : Summable pureCoeff :=
    (N.summable true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j).mul_left (θ * ρA)
  have hg0 : Summable g0 := summable_of_first (0 : Fin S.left.count → ℕ) hsum0φ
  have hlineR : ∀ n ∈ rightIdx, Summable
      (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
        if p.2 = n then rightCoeff n p.1 else 0) := by
    intro n hn
    exact summable_of_second n
      ((N.summable true (LayerTailRequest.right n) j).mul_left
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n))
  have hlineL : ∀ m ∈ leftIdx, Summable
      (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
        if p.1 = m then leftCoeff m p.2 else 0) := by
    intro m hm
    exact summable_of_first m
      ((N.summable true (LayerTailRequest.left m) j).mul_left
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m))
  have hgR : Summable gR := summable_sum hlineR
  have hgL : Summable gL := summable_sum hlineL
  have hbound : Summable bound := (hg0.add hgR).add hgL
  have hnormP : Summable
      (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
        ‖term (Fin.append p.1 p.2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hbound
  have hnorm : Summable (fun μ : LayerFastIndex S => ‖term μ‖) := by
    change Summable (fun μ : Fin (S.left.count + S.right.count) → ℕ => ‖term μ‖)
    exact ((Fin.appendEquiv S.left.count S.right.count).summable_iff
      (f := fun μ => ‖term μ‖)).mp hnormP
  have hterm : Summable term := Summable.of_norm hnorm
  have htsum0 : ∑' p, g0 p =
      (θ * ρA) * ∑' m, N.majorant true
        (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j m *
          N.fastRadius ^ additiveFastDegree m := by
    have hsumφ : ∑' p, g0 p = ∑' m, pureCoeff m := by
      rw [show g0 = fun p =>
          if p.1 = (0 : Fin S.left.count → ℕ) then pureCoeff p.2 else 0 from rfl]
      exact tsum_eq_of_first (0 : Fin S.left.count → ℕ) pureCoeff
    have hmul : ∑' n, pureCoeff n =
        (θ * ρA) * ∑' (n : Fin S.right.count → ℕ),
          N.majorant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j n *
            N.fastRadius ^ additiveFastDegree n := by
      have hφ : pureCoeff = fun n : Fin S.right.count → ℕ =>
          (θ * ρA) *
            (N.majorant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j n *
              N.fastRadius ^ additiveFastDegree n) := by
        funext n
        rfl
      rw [hφ, tsum_mul_left]
    exact hsumφ.trans hmul
  have hge0 : ∑' p, g0 p ≤ θ * ρA *
      (N.constant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) ^ (j + 1) *
        (j.factorial : ℝ)) := by
    rw [htsum0]
    exact mul_le_mul_of_nonneg_left
      (N.gevrey true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) j) (mul_nonneg hθ hρ0)
  have htsumR : ∑' p, gR p =
      ∑ n ∈ rightIdx, ∑' m, rightCoeff n m := by
    have hfun : gR = fun p => ∑ n ∈ rightIdx,
        if p.2 = n then rightCoeff n p.1 else 0 := rfl
    rw [hfun]
    refine (Summable.tsum_finsetSum
      (f := fun n (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)) =>
        if p.2 = n then rightCoeff n p.1 else (0 : ℝ)) hlineR).trans ?_
    refine Finset.sum_congr rfl ?_
    intro n _hn
    exact tsum_eq_of_second n (rightCoeff n)
  have hgeR : ∑' p, gR p ≤ θ * ‖ζ‖ * ∑ n ∈ rightIdx,
      N.fastRadius ^ additiveFastDegree n *
        (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)) := by
    rw [htsumR]
    have htermle : ∀ n ∈ rightIdx, ∑' m, rightCoeff n m ≤
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n) *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)) := by
      intro n hn
      have hsplit : ∑' (m : Fin S.left.count → ℕ), rightCoeff n m =
          (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n) *
            ∑' (m : Fin S.left.count → ℕ),
              N.majorant true (LayerTailRequest.right n) j m *
                N.fastRadius ^ additiveFastDegree m := by
        have hφ : rightCoeff n = fun m : Fin S.left.count → ℕ =>
            (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n) *
              (N.majorant true (LayerTailRequest.right n) j m *
                N.fastRadius ^ additiveFastDegree m) := by
          funext m
          rfl
        rw [hφ, tsum_mul_left]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (N.gevrey true (LayerTailRequest.right n) j)
        (mul_nonneg (mul_nonneg hθ (norm_nonneg _)) (pow_nonneg N.fast_positive.le _))
    have hsumle := Finset.sum_le_sum htermle
    have hrewrite : ∀ n ∈ rightIdx,
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree n) *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)) =
        θ * ‖ζ‖ * (N.fastRadius ^ additiveFastDegree n *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ))) := by
      intro n hn
      ring
    rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum] at hsumle
    exact hsumle
  have htsumL : ∑' p, gL p =
      ∑ m ∈ leftIdx, ∑' n, leftCoeff m n := by
    have hfun : gL = fun p => ∑ m ∈ leftIdx,
        if p.1 = m then leftCoeff m p.2 else 0 := rfl
    rw [hfun]
    refine (Summable.tsum_finsetSum
      (f := fun m (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)) =>
        if p.1 = m then leftCoeff m p.2 else (0 : ℝ)) hlineL).trans ?_
    refine Finset.sum_congr rfl ?_
    intro m _hm
    exact tsum_eq_of_first m (leftCoeff m)
  have hgeL : ∑' p, gL p ≤ θ * ‖ζ‖ * ∑ m ∈ leftIdx,
      N.fastRadius ^ additiveFastDegree m *
        (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ)) := by
    rw [htsumL]
    have htermle : ∀ m ∈ leftIdx, ∑' n, leftCoeff m n ≤
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m) *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ)) := by
      intro m hm
      have hsplit : ∑' (n : Fin S.right.count → ℕ), leftCoeff m n =
          (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m) *
            ∑' (n : Fin S.right.count → ℕ),
              N.majorant true (LayerTailRequest.left m) j n *
                N.fastRadius ^ additiveFastDegree n := by
        have hφ : leftCoeff m = fun n : Fin S.right.count → ℕ =>
            (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m) *
              (N.majorant true (LayerTailRequest.left m) j n *
                N.fastRadius ^ additiveFastDegree n) := by
          funext n
          rfl
        rw [hφ, tsum_mul_left]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (N.gevrey true (LayerTailRequest.left m) j)
        (mul_nonneg (mul_nonneg hθ (norm_nonneg _)) (pow_nonneg N.fast_positive.le _))
    have hsumle := Finset.sum_le_sum htermle
    have hrewrite : ∀ m ∈ leftIdx,
        (θ * ‖ζ‖ * N.fastRadius ^ additiveFastDegree m) *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ)) =
        θ * ‖ζ‖ * (N.fastRadius ^ additiveFastDegree m *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) := by
      intro m hm
      ring
    rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum] at hsumle
    exact hsumle
  have htsumBound : ∑' p, bound p = (∑' p, g0 p) + (∑' p, gR p) + ∑' p, gL p := by
    have hfun : bound = fun p => (g0 p + gR p) + gL p := by
      funext p
      simp [bound]
    rw [hfun, (hg0.add hgR).tsum_add hgL, hg0.tsum_add hgR]
  have hnormEq : ∑' μ, ‖term μ‖ =
      ∑' (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)),
        ‖term (Fin.append p.1 p.2)‖ :=
    tsum_layerIndex_eq_tsum_sidePair (fun μ => ‖term μ‖)
  have hnormLe : ∑' μ, ‖term μ‖ ≤ ∑' p, bound p := by
    rw [hnormEq]
    exact hnormP.tsum_le_tsum hpoint hbound
  refine ⟨?_, ?_⟩
  · simpa [term] using hterm
  · calc
      ‖∑' μ, term μ‖ ≤ ∑' μ, ‖term μ‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' p, bound p := hnormLe
      _ = (∑' p, g0 p) + (∑' p, gR p) + ∑' p, gL p := htsumBound
      _ ≤ θ * ρA * (N.constant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) ^
            (j + 1) * (j.factorial : ℝ)) +
          (θ * ‖ζ‖ * ∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
            (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ))) +
          (θ * ‖ζ‖ * ∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
            (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) := by
        exact add_le_add (add_le_add hge0 hgeR) hgeL
      _ = θ * (2 * B.amplitude / N.fastRadius) *
            (N.constant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) ^ (j + 1) *
              (j.factorial : ℝ)) +
          θ * ‖ζ‖ * (
            (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
              (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
            (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
              (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)))) := by
        simp only [ρA, leftIdx, rightIdx]
        ring

private theorem sum_weighted_gevery_le
    {n J : ℕ} {h : ℂ} {δ Rf : ℝ} {idx : Finset (Fin n → ℕ)}
    (C : (Fin n → ℕ) → ℝ)
    (hC : ∀ m ∈ idx, 0 ≤ C m) (hδC : ∀ m ∈ idx, δ * C m ≤ 1 / 2) (hRf : 0 ≤ Rf)
    (hclock : ‖h‖ * (J + 1) ≤ δ) :
    ∑ j ∈ Finset.range J, ‖h‖ ^ j *
        ∑ m ∈ idx, Rf ^ additiveFastDegree m *
          (C m ^ (j + 1) * (j.factorial : ℝ)) ≤
      2 * ∑ m ∈ idx, Rf ^ additiveFastDegree m * C m := by
  have hpull : ∀ j ∈ Finset.range J,
      ‖h‖ ^ j * ∑ m ∈ idx, Rf ^ additiveFastDegree m *
          (C m ^ (j + 1) * (j.factorial : ℝ)) =
        ∑ m ∈ idx, Rf ^ additiveFastDegree m *
          (‖h‖ ^ j * (C m ^ (j + 1) * (j.factorial : ℝ))) := by
    intro j _hj
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _hm
    ring
  rw [Finset.sum_congr rfl hpull, Finset.sum_comm]
  have hle : ∑ m ∈ idx, ∑ j ∈ Finset.range J,
      Rf ^ additiveFastDegree m *
        (‖h‖ ^ j * (C m ^ (j + 1) * (j.factorial : ℝ))) ≤
      ∑ m ∈ idx, Rf ^ additiveFastDegree m * (2 * C m) := by
    refine Finset.sum_le_sum ?_
    intro m hm
    have hsum : ∑ j ∈ Finset.range J,
        Rf ^ additiveFastDegree m *
          (‖h‖ ^ j * (C m ^ (j + 1) * (j.factorial : ℝ))) =
        Rf ^ additiveFastDegree m * ∑ j ∈ Finset.range J,
          ‖h‖ ^ j * (C m ^ (j + 1) * (j.factorial : ℝ)) := by
      rw [Finset.mul_sum]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left
      (gevery_clock_sum_le (hC m hm) (hδC m hm) hclock) (pow_nonneg hRf _)
  have hfactor : ∑ m ∈ idx, Rf ^ additiveFastDegree m * (2 * C m) =
      2 * ∑ m ∈ idx, Rf ^ additiveFastDegree m * C m := by
    have hpoint : ∀ m ∈ idx, Rf ^ additiveFastDegree m * (2 * C m) =
        2 * (Rf ^ additiveFastDegree m * C m) := by
      intro m _hm
      ring
    rw [Finset.sum_congr rfl hpoint, Finset.mul_sum]
  exact hle.trans (le_of_eq hfactor)

private theorem clock_fraction_le {sumC C : ℝ} (hsum : 0 ≤ sumC) (_hC0 : 0 ≤ C) (hC : C ≤ sumC) :
    (1 / (2 * (1 + sumC))) * C ≤ 1 / 2 := by
  have hden : 0 < 1 + sumC := by linarith
  have htwo : 0 < 2 * (1 + sumC) := mul_pos (by norm_num) hden
  have hdiv : (1 / (2 * (1 + sumC))) * C = C / (2 * (1 + sumC)) := by ring
  rw [hdiv]
  have hle : C / (2 * (1 + sumC)) ≤ (1 + sumC) / (2 * (1 + sumC)) :=
    div_le_div_of_nonneg_right (le_trans hC (by linarith)) htwo.le
  have heq : (1 + sumC) / (2 * (1 + sumC)) = 1 / 2 := by field_simp [hden.ne']
  exact hle.trans heq.le

set_option maxHeartbeats 4000000 in
private theorem norm_clocked_inner_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (hB : B.amplitude ≤ layerChargeAmplitude N)
    (K J : ℕ) (h : ℂ) {ζnorm θ δ Cpure : ℝ}
    (hζ0 : 0 ≤ ζnorm) (hθ : 0 ≤ θ) (hCpure0 : 0 ≤ Cpure)
    (hCpure : Cpure ≤ 1 + N.constant true (.left 0) + N.constant true (.right 0))
    (hδCpure : δ * Cpure ≤ 1 / 2)
    (hδL : ∀ m ∈ boundedSideIndices S.left.count K,
      δ * N.constant true (LayerTailRequest.left m) ≤ 1 / 2)
    (hδR : ∀ n ∈ boundedSideIndices S.right.count K,
      δ * N.constant true (LayerTailRequest.right n) ≤ 1 / 2)
    (hζCK : ζnorm * (2 * (
        (∑ m ∈ boundedSideIndices S.left.count K,
          N.fastRadius ^ additiveFastDegree m * N.constant true (LayerTailRequest.left m)) +
        (∑ n ∈ boundedSideIndices S.right.count K,
          N.fastRadius ^ additiveFastDegree n *
            N.constant true (LayerTailRequest.right n)))) ≤ N.stateRadius / 64)
    (z : ℕ → ℂ)
    (hz : ∀ j ∈ Finset.range J, ‖z j‖ ≤
      θ * (2 * B.amplitude / N.fastRadius) *
        (Cpure ^ (j + 1) * (j.factorial : ℝ)) +
      θ * ζnorm * (
        (∑ m ∈ boundedSideIndices S.left.count K, N.fastRadius ^ additiveFastDegree m *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
        (∑ n ∈ boundedSideIndices S.right.count K, N.fastRadius ^ additiveFastDegree n *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)))))
    (hclock : ‖h‖ * (J + 1) ≤ δ) :
    ‖∑ j ∈ Finset.range J, h ^ j * z j‖ ≤ θ * (N.stateRadius / 32) := by
  let leftIdx := boundedSideIndices S.left.count K
  let rightIdx := boundedSideIndices S.right.count K
  let ρA : ℝ := 2 * B.amplitude / N.fastRadius
  have hρ0 : 0 ≤ ρA := by
    rw [show ρA = 2 * B.amplitude / N.fastRadius from rfl]
    exact div_nonneg (mul_nonneg (by norm_num) B.amplitude_positive.le) N.fast_positive.le
  have hnormSum : ‖∑ j ∈ Finset.range J, h ^ j * z j‖ ≤
      ∑ j ∈ Finset.range J, ‖h‖ ^ j * ‖z j‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro j _hj
    calc
      ‖h ^ j * z j‖ ≤ ‖h ^ j‖ * ‖z j‖ := norm_mul_le _ _
      _ = ‖h‖ ^ j * ‖z j‖ := by rw [norm_pow]
  have hterm : ∀ j ∈ Finset.range J, ‖h‖ ^ j * ‖z j‖ ≤
      θ * ρA * (‖h‖ ^ j * (Cpure ^ (j + 1) * (j.factorial : ℝ))) +
      θ * ζnorm * (‖h‖ ^ j * (
        (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
        (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ))))) := by
    intro j hj
    have hzj := hz j hj
    have hmul := mul_le_mul_of_nonneg_left hzj (pow_nonneg (norm_nonneg h) j)
    refine hmul.trans (le_of_eq ?_)
    ring
  have hsplit := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsplit
  have hpure : ∑ j ∈ Finset.range J,
      θ * ρA * (‖h‖ ^ j * (Cpure ^ (j + 1) * (j.factorial : ℝ))) ≤
      θ * (N.stateRadius / 64) := by
    have hsum : ∑ j ∈ Finset.range J,
        θ * ρA * (‖h‖ ^ j * (Cpure ^ (j + 1) * (j.factorial : ℝ))) =
        (θ * ρA) * ∑ j ∈ Finset.range J,
          ‖h‖ ^ j * (Cpure ^ (j + 1) * (j.factorial : ℝ)) := by
      rw [Finset.mul_sum]
    rw [hsum]
    have hgev := gevery_clock_sum_le hCpure0 hδCpure hclock
    have hmul := mul_le_mul_of_nonneg_left hgev (mul_nonneg hθ hρ0)
    have hpureClock := pure_side_clock_le B hB hCpure0 hCpure
    have hassoc : (θ * ρA) * (2 * Cpure) = θ * (2 * ρA * Cpure) := by ring
    have hρeq : 2 * ρA * Cpure = 2 * (2 * B.amplitude / N.fastRadius) * Cpure := rfl
    calc
      (θ * ρA) * ∑ j ∈ Finset.range J,
          ‖h‖ ^ j * (Cpure ^ (j + 1) * (j.factorial : ℝ)) ≤
          (θ * ρA) * (2 * Cpure) := hmul
      _ = θ * (2 * ρA * Cpure) := hassoc
      _ = θ * (2 * (2 * B.amplitude / N.fastRadius) * Cpure) := by rw [hρeq]
      _ ≤ θ * (N.stateRadius / 64) := mul_le_mul_of_nonneg_left hpureClock hθ
  have hmixed : ∑ j ∈ Finset.range J,
      θ * ζnorm * (‖h‖ ^ j * (
        (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
        (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ))))) ≤
      θ * (N.stateRadius / 64) := by
    have hsumj : ∑ j ∈ Finset.range J,
        θ * ζnorm * (‖h‖ ^ j * (
          (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
            (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
          (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
            (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ))))) =
        (θ * ζnorm) * ∑ j ∈ Finset.range J, ‖h‖ ^ j * (
          (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
            (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
          (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
            (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)))) := by
      rw [Finset.mul_sum]
    have hdist : ∑ j ∈ Finset.range J, ‖h‖ ^ j * (
        (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
          (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
        (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
          (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)))) =
        ∑ j ∈ Finset.range J, ‖h‖ ^ j *
          ∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
            (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ)) +
        ∑ j ∈ Finset.range J, ‖h‖ ^ j *
          ∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
            (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)) := by
      have hpoint : ∀ j ∈ Finset.range J, ‖h‖ ^ j * (
          (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
            (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
          (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
            (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)))) =
          ‖h‖ ^ j * ∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
            (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ)) +
          ‖h‖ ^ j * ∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
            (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)) := by
        intro j _hj
        ring
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
    rw [hsumj, hdist]
    have hL := sum_weighted_gevery_le
      (fun m => N.constant true (LayerTailRequest.left m))
      (fun m _ => (N.constant_positive true (LayerTailRequest.left m)).le) hδL
      N.fast_positive.le hclock
    have hR := sum_weighted_gevery_le
      (fun n => N.constant true (LayerTailRequest.right n))
      (fun n _ => (N.constant_positive true (LayerTailRequest.right n)).le) hδR
      N.fast_positive.le hclock
    have hadd := add_le_add hL hR
    have hfac : (θ * ζnorm) *
        (2 * ∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
            N.constant true (LayerTailRequest.left m) +
          2 * ∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
            N.constant true (LayerTailRequest.right n)) =
        θ * (ζnorm * (2 * (
          (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
            N.constant true (LayerTailRequest.left m)) +
          (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
            N.constant true (LayerTailRequest.right n))))) := by
      ring
    have hCK : θ * (ζnorm * (2 * (
        (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
          N.constant true (LayerTailRequest.left m)) +
        (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
          N.constant true (LayerTailRequest.right n))))) ≤
        θ * (N.stateRadius / 64) :=
      mul_le_mul_of_nonneg_left hζCK hθ
    calc
      (θ * ζnorm) * (∑ j ∈ Finset.range J, ‖h‖ ^ j *
            ∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
              (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ)) +
          ∑ j ∈ Finset.range J, ‖h‖ ^ j *
            ∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
              (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ))) ≤
          (θ * ζnorm) * (2 * ∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
              N.constant true (LayerTailRequest.left m) +
            2 * ∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
              N.constant true (LayerTailRequest.right n)) :=
        mul_le_mul_of_nonneg_left hadd (mul_nonneg hθ hζ0)
      _ = θ * (ζnorm * (2 * (
            (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
              N.constant true (LayerTailRequest.left m)) +
            (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
              N.constant true (LayerTailRequest.right n))))) := hfac
      _ ≤ θ * (N.stateRadius / 64) := hCK
  calc
    ‖∑ j ∈ Finset.range J, h ^ j * z j‖ ≤
        ∑ j ∈ Finset.range J, ‖h‖ ^ j * ‖z j‖ := hnormSum
    _ ≤ (∑ j ∈ Finset.range J,
          θ * ρA * (‖h‖ ^ j * (Cpure ^ (j + 1) * (j.factorial : ℝ)))) +
        ∑ j ∈ Finset.range J,
          θ * ζnorm * (‖h‖ ^ j * (
            (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
              (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
            (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
              (N.constant true (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ))))) :=
      hsplit
    _ ≤ θ * (N.stateRadius / 64) + θ * (N.stateRadius / 64) := add_le_add hpure hmixed
    _ = θ * (N.stateRadius / 32) := by ring

private theorem tsum_retained_sub
    {S : LayerSpec} (K : ℕ) (E : ComplexSpace (layerFastDimension S))
    (c c' : LayerFastIndex S → ℂ)
    (hc : Summable (fun μ : LayerFastIndex S =>
      if chargeRetained S K μ then c μ * fastMonomial E μ else 0))
    (hc' : Summable (fun μ : LayerFastIndex S =>
      if chargeRetained S K μ then c' μ * fastMonomial E μ else 0)) :
    (∑' μ : LayerFastIndex S, if chargeRetained S K μ then c μ * fastMonomial E μ else 0) -
        (∑' μ : LayerFastIndex S, if chargeRetained S K μ then c' μ * fastMonomial E μ else 0) =
      ∑' μ : LayerFastIndex S, if chargeRetained S K μ then
        (c μ - c' μ) * fastMonomial E μ else 0 := by
  have hpoint : (fun μ : LayerFastIndex S =>
      (if chargeRetained S K μ then c μ * fastMonomial E μ else 0) -
        (if chargeRetained S K μ then c' μ * fastMonomial E μ else 0)) =
      fun μ => if chargeRetained S K μ then (c μ - c' μ) * fastMonomial E μ else 0 := by
    funext μ
    by_cases hret : chargeRetained S K μ
    · rw [ite_eq_left hret, ite_eq_left hret, ite_eq_left hret, sub_mul]
    · rw [ite_eq_right hret, ite_eq_right hret, ite_eq_right hret]
      exact sub_self (0 : ℂ)
  rw [(hc.tsum_sub hc').symm]
  exact tsum_congr (congrFun hpoint)

private theorem ball_two_lt_three
    {S : LayerSpec} {R : LayerRectification S} (N : LayerFormalNormalization R)
    {z : ℂ} (hz : z ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) :
    ‖z - (S.base.stateCenter : ℂ)‖ < 3 * N.stateRadius := by
  have h2 : ‖z - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  exact h2.trans (by nlinarith [N.state_positive])

private theorem norm_state_majorant_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (j : ℕ) {w : LayerBoundedPoint S} {s z : ℂ}
    (hs : s ∈ layerTimeRoom (2 * N.timeRadius))
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius))
    (hz : ‖z - (S.base.stateCenter : ℂ)‖ < 3 * N.stateRadius)
    (r : LayerTailRequest S) (ν : Fin r.dimension → ℕ) :
    ‖N.transform j (r.index ν) (s, z, w.2.2.2)‖ ≤ N.majorant true r j ν := by
  simpa using N.majorizes true r j ν (s, z, w.2.2.2)
    (endpointPoint_mem_oneRateBox B hs hz hw)

private theorem norm_state_slice_majorant_sub
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (j : ℕ) {w : LayerBoundedPoint S} {s u u' : ℂ}
    (hs : s ∈ layerTimeRoom (2 * N.timeRadius))
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius))
    (hu : u ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius))
    (hu' : u' ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius))
    (r : LayerTailRequest S) (ν : Fin r.dimension → ℕ) :
    ‖N.transform j (r.index ν) (s, u, w.2.2.2) -
        N.transform j (r.index ν) (s, u', w.2.2.2)‖ ≤
      (‖u - u'‖ / N.stateRadius) * N.majorant true r j ν := by
  have hM : ∀ z : ℂ, ‖z - (S.base.stateCenter : ℂ)‖ < 3 * N.stateRadius →
      ‖N.transform j (r.index ν) (s, z, w.2.2.2)‖ ≤ N.majorant true r j ν :=
    fun z hz => norm_state_majorant_le B j hs hw hz r ν
  have hslice := norm_transform_slice_sub B j (r.index ν) hs hw hM hu hu'
  exact hslice.trans (le_of_eq
    (div_mul_comm (N.majorant true r j ν) N.stateRadius ‖u - u'‖))

private theorem transform_append_zero_zero
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (j : ℕ) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) :
    N.transform j (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) x = 0 := by
  rw [append_zero_zero]
  exact transform_zero_index j hx

set_option maxHeartbeats 4000000

/- Proof sketch. At `layerEndpointRight S w ζ = (e, d ζ ^ b)` (and symmetrically at `layerEndpointLeft`): monomials with right part zero form the pure tail of request `.right 0` in `e` alone, bounded by `2 (2 B.amplitude / N.fastRadius) C ^ (j+1) j!` (`N.majorizes true`, `N.gevrey true`, `μ = 0` contributes `0`); every other retained monomial carries `ζ ^ B` with `B ≥ 1` and belongs to finitely many fixed-side tails, so it is `≤ ‖ζ‖ * C_K`. With `‖h‖ ^ j j! ≤ δ ^ j`, `δ C ≤ 1/2`, the transform is `≤ N.stateRadius / 64 + ‖ζ‖ C_K' ≤ N.stateRadius / 32` on the 3-box for `ρ` small (`hB`, `layerChargeAmplitude`; amplitudes `< 2 B.amplitude < N.fastRadius / 8` by `B.amplitude_room`). The state Lipschitz bound on the ball of radius `2 N.stateRadius` follows from Cauchy's estimate on disks of radius `N.stateRadius` (analyticity: `analyticOnNhd_chargeTransform`) and convexity: `‖∂ᵤ T‖ ≤ (N.stateRadius / 32) / N.stateRadius ≤ 1/2`. -/
/-- At the endpoint layers with small layer exponential and inverse clock of size proportional to the inverse slow order, the reduced transform is small and half-Lipschitz in the state on the doubled state ball. -/
theorem reducedTransform_endpoint_bounds {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) (K : ℕ) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (J : ℕ) (w : LayerBoundedPoint S) (ζ h s u u' : ℂ),
      w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
      ‖ζ‖ < ρ → ‖h‖ * (J + 1) ≤ δ → s ∈ layerTimeRoom (2 * N.timeRadius) →
      u ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) →
      u' ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) →
      ∀ E ∈ ({layerEndpointRight S w ζ, layerEndpointLeft S w ζ} :
          Set (ComplexSpace (layerFastDimension S))),
        ‖chargeTransform N K J (s, u, w.2.2.2) E h‖ ≤ N.stateRadius / 16 ∧
        ‖chargeTransform N K J (s, u, w.2.2.2) E h - chargeTransform N K J (s, u', w.2.2.2) E h‖ ≤
          ‖u - u'‖ / 2 := by
  let leftIdx := boundedSideIndices S.left.count K
  let rightIdx := boundedSideIndices S.right.count K
  let sumC : ℝ :=
    (∑ m ∈ leftIdx, N.constant true (LayerTailRequest.left m)) +
    (∑ n ∈ rightIdx, N.constant true (LayerTailRequest.right n))
  let weighted : ℝ :=
    (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
        N.constant true (LayerTailRequest.left m)) +
    (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
        N.constant true (LayerTailRequest.right n))
  let δ : ℝ := 1 / (2 * (1 + sumC))
  let ρ : ℝ := min 1 ((N.stateRadius / 64) / (2 * weighted + 1))
  have hsumC0 : 0 ≤ sumC := by
    rw [show sumC =
        (∑ m ∈ leftIdx, N.constant true (LayerTailRequest.left m)) +
        (∑ n ∈ rightIdx, N.constant true (LayerTailRequest.right n)) from rfl]
    exact add_nonneg
      (Finset.sum_nonneg fun m _ => (N.constant_positive true (LayerTailRequest.left m)).le)
      (Finset.sum_nonneg fun n _ => (N.constant_positive true (LayerTailRequest.right n)).le)
  have hw0 : 0 ≤ weighted := by
    rw [show weighted =
        (∑ m ∈ leftIdx, N.fastRadius ^ additiveFastDegree m *
            N.constant true (LayerTailRequest.left m)) +
        (∑ n ∈ rightIdx, N.fastRadius ^ additiveFastDegree n *
            N.constant true (LayerTailRequest.right n)) from rfl]
    exact add_nonneg
      (Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg N.fast_positive.le _)
        (N.constant_positive true (LayerTailRequest.left m)).le)
      (Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg N.fast_positive.le _)
        (N.constant_positive true (LayerTailRequest.right n)).le)
  have hρpos : 0 < ρ := by
    have hden : 0 < 2 * weighted + 1 := by linarith
    rw [show ρ = min 1 ((N.stateRadius / 64) / (2 * weighted + 1)) from rfl]
    exact lt_min one_pos (div_pos (div_pos N.state_positive (by norm_num)) hden)
  have hδpos : 0 < δ := by
    have hden : 0 < 2 * (1 + sumC) := mul_pos (by norm_num) (by linarith)
    rw [show δ = 1 / (2 * (1 + sumC)) from rfl]
    exact div_pos one_pos hden
  have hconstL : ∀ m ∈ leftIdx, N.constant true (LayerTailRequest.left m) ≤ sumC := by
    intro m hm
    have hr : 0 ≤ ∑ n ∈ rightIdx, N.constant true (LayerTailRequest.right n) :=
      Finset.sum_nonneg fun n _ => (N.constant_positive true (LayerTailRequest.right n)).le
    have hs : N.constant true (LayerTailRequest.left m) ≤
        ∑ i ∈ leftIdx, N.constant true (LayerTailRequest.left i) :=
      Finset.single_le_sum
        (fun i _ => (N.constant_positive true (LayerTailRequest.left i)).le) hm
    have htail : ∑ i ∈ leftIdx, N.constant true (LayerTailRequest.left i) ≤ sumC := by
      rw [show sumC =
          (∑ i ∈ leftIdx, N.constant true (LayerTailRequest.left i)) +
          (∑ n ∈ rightIdx, N.constant true (LayerTailRequest.right n)) from rfl]
      exact le_add_of_nonneg_right hr
    exact le_trans hs htail
  have hconstR : ∀ n ∈ rightIdx, N.constant true (LayerTailRequest.right n) ≤ sumC := by
    intro n hn
    have hl : 0 ≤ ∑ m ∈ leftIdx, N.constant true (LayerTailRequest.left m) :=
      Finset.sum_nonneg fun m _ => (N.constant_positive true (LayerTailRequest.left m)).le
    have hs : N.constant true (LayerTailRequest.right n) ≤
        ∑ i ∈ rightIdx, N.constant true (LayerTailRequest.right i) :=
      Finset.single_le_sum
        (fun i _ => (N.constant_positive true (LayerTailRequest.right i)).le) hn
    have htail : ∑ i ∈ rightIdx, N.constant true (LayerTailRequest.right i) ≤ sumC := by
      rw [show sumC =
          (∑ m ∈ leftIdx, N.constant true (LayerTailRequest.left m)) +
          (∑ i ∈ rightIdx, N.constant true (LayerTailRequest.right i)) from rfl]
      exact le_add_of_nonneg_left hl
    exact le_trans hs htail
  have hmemL0 : (0 : Fin S.left.count → ℕ) ∈ leftIdx := zero_mem_boundedSideIndices _ _
  have hmemR0 : (0 : Fin S.right.count → ℕ) ∈ rightIdx := zero_mem_boundedSideIndices _ _
  have hCpureLden : N.constant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) ≤
      1 + N.constant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) +
        N.constant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) := by
    linarith [N.constant_positive true
      (LayerTailRequest.right (0 : Fin S.right.count → ℕ))]
  have hCpureRden : N.constant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) ≤
      1 + N.constant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) +
        N.constant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) := by
    linarith [N.constant_positive true
      (LayerTailRequest.left (0 : Fin S.left.count → ℕ))]
  have hδL : ∀ m ∈ boundedSideIndices S.left.count K,
      δ * N.constant true (LayerTailRequest.left m) ≤ 1 / 2 := by
    intro m hm
    exact clock_fraction_le hsumC0
      (N.constant_positive true (LayerTailRequest.left m)).le (hconstL m hm)
  have hδR : ∀ n ∈ boundedSideIndices S.right.count K,
      δ * N.constant true (LayerTailRequest.right n) ≤ 1 / 2 := by
    intro n hn
    exact clock_fraction_le hsumC0
      (N.constant_positive true (LayerTailRequest.right n)).le (hconstR n hn)
  have hδPureL : δ * N.constant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)) ≤
      1 / 2 :=
    clock_fraction_le hsumC0
      (N.constant_positive true (LayerTailRequest.left (0 : Fin S.left.count → ℕ))).le
      (hconstL 0 hmemL0)
  have hδPureR : δ * N.constant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)) ≤
      1 / 2 :=
    clock_fraction_le hsumC0
      (N.constant_positive true (LayerTailRequest.right (0 : Fin S.right.count → ℕ))).le
      (hconstR 0 hmemR0)
  refine ⟨ρ, δ, hρpos, hδpos, ?_⟩
  intro J w ζ h s u u' hw hζ hclock hs hu hu' E hE
  have hζle : ‖ζ‖ ≤ 1 := le_trans (le_of_lt hζ) (by
    rw [show ρ = min 1 ((N.stateRadius / 64) / (2 * weighted + 1)) from rfl]
    exact min_le_left _ _)
  have hζCK : ‖ζ‖ * (2 * (
      (∑ m ∈ boundedSideIndices S.left.count K,
          N.fastRadius ^ additiveFastDegree m * N.constant true (LayerTailRequest.left m)) +
      (∑ n ∈ boundedSideIndices S.right.count K,
          N.fastRadius ^ additiveFastDegree n *
            N.constant true (LayerTailRequest.right n)))) ≤ N.stateRadius / 64 := by
    have hden : 0 < 2 * weighted + 1 := by linarith
    have hlt : ‖ζ‖ * (2 * weighted + 1) < N.stateRadius / 64 := by
      have hratio : ‖ζ‖ < (N.stateRadius / 64) / (2 * weighted + 1) :=
        lt_of_lt_of_le hζ (by
          rw [show ρ = min 1 ((N.stateRadius / 64) / (2 * weighted + 1)) from rfl]
          exact min_le_right _ _)
      have hmul := mul_lt_mul_of_pos_right hratio hden
      rwa [div_mul_cancel₀ (N.stateRadius / 64) hden.ne'] at hmul
    have hle : ‖ζ‖ * (2 * weighted) ≤ ‖ζ‖ * (2 * weighted + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have hfin := le_trans hle hlt.le
    rw [show 2 * weighted = 2 * (
        (∑ m ∈ boundedSideIndices S.left.count K,
            N.fastRadius ^ additiveFastDegree m * N.constant true (LayerTailRequest.left m)) +
        (∑ n ∈ boundedSideIndices S.right.count K,
            N.fastRadius ^ additiveFastDegree n *
              N.constant true (LayerTailRequest.right n))) from rfl] at hfin
    exact hfin
  have side (Cpure : ℝ) (hCpure0 : 0 ≤ Cpure)
      (hCpureDen : Cpure ≤ 1 + N.constant true (LayerTailRequest.left 0) +
        N.constant true (LayerTailRequest.right 0))
      (hδCpure : δ * Cpure ≤ 1 / 2)
      (E₀ : ComplexSpace (layerFastDimension S))
      (hpack : ∀ (j : ℕ) (θ : ℝ), 0 ≤ θ → (c : LayerFastIndex S → ℂ) →
        (∀ (r : LayerTailRequest S) (ν : Fin r.dimension → ℕ),
          ‖c (r.index ν)‖ ≤ θ * N.majorant true r j ν) →
        c (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) = 0 →
        Summable (fun μ : LayerFastIndex S =>
          if chargeRetained S K μ then c μ * fastMonomial E₀ μ else 0) ∧
        ‖∑' μ : LayerFastIndex S, if chargeRetained S K μ then
            c μ * fastMonomial E₀ μ else 0‖ ≤
          θ * (2 * B.amplitude / N.fastRadius) *
            (Cpure ^ (j + 1) * (j.factorial : ℝ)) +
          θ * ‖ζ‖ * (
            (∑ m ∈ boundedSideIndices S.left.count K, N.fastRadius ^ additiveFastDegree m *
              (N.constant true (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ))) +
            (∑ n ∈ boundedSideIndices S.right.count K, N.fastRadius ^ additiveFastDegree n *
              (N.constant true (LayerTailRequest.right n) ^ (j + 1) *
                (j.factorial : ℝ))))) :
      ‖chargeTransform N K J (s, u, w.2.2.2) E₀ h‖ ≤ N.stateRadius / 16 ∧
        ‖chargeTransform N K J (s, u, w.2.2.2) E₀ h -
            chargeTransform N K J (s, u', w.2.2.2) E₀ h‖ ≤ ‖u - u'‖ / 2 := by
    have hxu : (s, u, w.2.2.2) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) :=
      endpointPoint_mem_oneRateBox B hs (ball_two_lt_three N hu) hw
    have hxu' : (s, u', w.2.2.2) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) :=
      endpointPoint_mem_oneRateBox B hs (ball_two_lt_three N hu') hw
    have hθ1 : (0 : ℝ) ≤ 1 := zero_le_one
    have hθd : 0 ≤ ‖u - u'‖ / N.stateRadius :=
      div_nonneg (norm_nonneg _) N.state_positive.le
    have hcVal : ∀ j (r : LayerTailRequest S) (ν : Fin r.dimension → ℕ),
        ‖N.transform j (r.index ν) (s, u, w.2.2.2)‖ ≤
          (1 : ℝ) * N.majorant true r j ν := by
      intro j r ν
      exact (norm_state_majorant_le B j hs hw (ball_two_lt_three N hu) r ν).trans
        (le_of_eq (one_mul (N.majorant true r j ν)).symm)
    have hcVal' : ∀ j (r : LayerTailRequest S) (ν : Fin r.dimension → ℕ),
        ‖N.transform j (r.index ν) (s, u', w.2.2.2)‖ ≤
          (1 : ℝ) * N.majorant true r j ν := by
      intro j r ν
      exact (norm_state_majorant_le B j hs hw (ball_two_lt_three N hu') r ν).trans
        (le_of_eq (one_mul (N.majorant true r j ν)).symm)
    have hc0Val : ∀ j, N.transform j
        (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ))
        (s, u, w.2.2.2) = 0 :=
      fun j => transform_append_zero_zero j hxu
    have hc0Val' : ∀ j, N.transform j
        (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ))
        (s, u', w.2.2.2) = 0 :=
      fun j => transform_append_zero_zero j hxu'
    have hcDiff : ∀ j (r : LayerTailRequest S) (ν : Fin r.dimension → ℕ),
        ‖N.transform j (r.index ν) (s, u, w.2.2.2) -
            N.transform j (r.index ν) (s, u', w.2.2.2)‖ ≤
          (‖u - u'‖ / N.stateRadius) * N.majorant true r j ν :=
      fun j r ν => norm_state_slice_majorant_sub B j hs hw hu hu' r ν
    have hc0Diff : ∀ j, N.transform j
          (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ))
          (s, u, w.2.2.2) -
        N.transform j
          (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ))
          (s, u', w.2.2.2) = 0 := by
      intro j
      rw [hc0Val j, hc0Val' j]
      exact sub_self (0 : ℂ)
    have hSu : ∀ j, Summable (fun μ : LayerFastIndex S =>
        if chargeRetained S K μ then
          N.transform j μ (s, u, w.2.2.2) * fastMonomial E₀ μ else 0) := by
      intro j
      exact (hpack j 1 hθ1 (fun μ => N.transform j μ (s, u, w.2.2.2)) (hcVal j) (hc0Val j)).1
    have hSu' : ∀ j, Summable (fun μ : LayerFastIndex S =>
        if chargeRetained S K μ then
          N.transform j μ (s, u', w.2.2.2) * fastMonomial E₀ μ else 0) := by
      intro j
      exact (hpack j 1 hθ1 (fun μ => N.transform j μ (s, u', w.2.2.2)) (hcVal' j) (hc0Val' j)).1
    have hvalue : ‖chargeTransform N K J (s, u, w.2.2.2) E₀ h‖ ≤ N.stateRadius / 16 := by
      have hclocked := norm_clocked_inner_le B hB K J h (norm_nonneg ζ) hθ1 hCpure0 hCpureDen
        hδCpure hδL hδR hζCK
        (fun j => ∑' μ : LayerFastIndex S, if chargeRetained S K μ then
          N.transform j μ (s, u, w.2.2.2) * fastMonomial E₀ μ else 0)
        (fun j _hj => (hpack j 1 hθ1 (fun μ => N.transform j μ (s, u, w.2.2.2))
          (hcVal j) (hc0Val j)).2) hclock
      have hcharge : chargeTransform N K J (s, u, w.2.2.2) E₀ h =
          ∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
            if chargeRetained S K μ then
              N.transform j μ (s, u, w.2.2.2) * fastMonomial E₀ μ else 0 := by
        unfold chargeTransform
        rfl
      calc
        ‖chargeTransform N K J (s, u, w.2.2.2) E₀ h‖ =
            ‖∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
              if chargeRetained S K μ then
                N.transform j μ (s, u, w.2.2.2) * fastMonomial E₀ μ else 0‖ := by
          rw [hcharge]
        _ ≤ (1 : ℝ) * (N.stateRadius / 32) := hclocked
        _ = N.stateRadius / 32 := by rw [one_mul]
        _ ≤ N.stateRadius / 16 :=
          div_le_div_of_nonneg_left N.state_positive.le
            (by norm_num : (0 : ℝ) < 16) (by norm_num : (16 : ℝ) ≤ 32)
    have hdiff : ‖chargeTransform N K J (s, u, w.2.2.2) E₀ h -
        chargeTransform N K J (s, u', w.2.2.2) E₀ h‖ ≤ ‖u - u'‖ / 2 := by
      have hsub : chargeTransform N K J (s, u, w.2.2.2) E₀ h -
          chargeTransform N K J (s, u', w.2.2.2) E₀ h =
          ∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
            if chargeRetained S K μ then
              (N.transform j μ (s, u, w.2.2.2) - N.transform j μ (s, u', w.2.2.2)) *
                fastMonomial E₀ μ else 0 := by
        unfold chargeTransform
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _hj
        rw [← mul_sub]
        refine congrArg (fun z : ℂ => h ^ j * z) ?_
        exact tsum_retained_sub K E₀
          (fun μ => N.transform j μ (s, u, w.2.2.2))
          (fun μ => N.transform j μ (s, u', w.2.2.2))
          (hSu j) (hSu' j)
      have hclocked := norm_clocked_inner_le B hB K J h (norm_nonneg ζ) hθd hCpure0 hCpureDen
        hδCpure hδL hδR hζCK
        (fun j => ∑' μ : LayerFastIndex S, if chargeRetained S K μ then
          (N.transform j μ (s, u, w.2.2.2) - N.transform j μ (s, u', w.2.2.2)) *
            fastMonomial E₀ μ else 0)
        (fun j _hj => (hpack j (‖u - u'‖ / N.stateRadius) hθd
          (fun μ => N.transform j μ (s, u, w.2.2.2) - N.transform j μ (s, u', w.2.2.2))
          (hcDiff j) (hc0Diff j)).2) hclock
      calc
        ‖chargeTransform N K J (s, u, w.2.2.2) E₀ h -
            chargeTransform N K J (s, u', w.2.2.2) E₀ h‖ =
            ‖∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
              if chargeRetained S K μ then
                (N.transform j μ (s, u, w.2.2.2) - N.transform j μ (s, u', w.2.2.2)) *
                  fastMonomial E₀ μ else 0‖ := by
          rw [hsub]
        _ ≤ (‖u - u'‖ / N.stateRadius) * (N.stateRadius / 32) := hclocked
        _ = ‖u - u'‖ / 32 := div_mul_div_cancel₀ N.state_positive.ne'
        _ ≤ ‖u - u'‖ / 2 :=
          div_le_div_of_nonneg_left (norm_nonneg _)
            (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 32)
    exact ⟨hvalue, hdiff⟩
  rcases (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hE) with hER | hEL
  · rw [hER]
    exact side (N.constant true (LayerTailRequest.right (0 : Fin S.right.count → ℕ)))
      (N.constant_positive true (LayerTailRequest.right (0 : Fin S.right.count → ℕ))).le
      hCpureRden hδPureR (layerEndpointRight S w ζ)
      (fun j θ hθ c hc hc0 => norm_endpointRight_inner_le B K j hw hθ hζle c hc hc0)
  · rw [hEL]
    exact side (N.constant true (LayerTailRequest.left (0 : Fin S.left.count → ℕ)))
      (N.constant_positive true (LayerTailRequest.left (0 : Fin S.left.count → ℕ))).le
      hCpureLden hδPureL (layerEndpointLeft S w ζ)
      (fun j θ hθ c hc hc0 => norm_endpointLeft_inner_le B K j hw hθ hζle c hc hc0)

end Hilbert16.OneRateLayers
