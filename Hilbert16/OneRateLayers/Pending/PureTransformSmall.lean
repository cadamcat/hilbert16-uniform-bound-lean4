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
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Smallness of the pure one-side tails
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem eq_zero_of_additiveFastDegree_zero {n : ℕ} {ν : Fin n → ℕ}
    (h : additiveFastDegree ν = 0) : ν = 0 := by
  ext i
  change ν i = 0
  have : ν i ≤ additiveFastDegree ν := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private theorem index_left_zero_injective (S : LayerSpec) :
    Function.Injective ((LayerTailRequest.left (S := S) 0).index) := by
  intro ν₁ ν₂ h
  ext i
  have h' := congr_fun h (Fin.natAdd S.left.count i)
  change (Fin.append 0 ν₁) (Fin.natAdd S.left.count i) = (Fin.append 0 ν₂) (Fin.natAdd S.left.count i) at h'
  rw [Fin.append_right, Fin.append_right] at h'
  exact h'

private theorem index_right_zero_injective (S : LayerSpec) :
    Function.Injective ((LayerTailRequest.right (S := S) 0).index) := by
  intro ν₁ ν₂ h
  ext i
  have h' := congr_fun h (Fin.castAdd S.right.count i)
  change (Fin.append ν₁ 0) (Fin.castAdd S.right.count i) = (Fin.append ν₂ 0) (Fin.castAdd S.right.count i) at h'
  rw [Fin.append_left, Fin.append_left] at h'
  exact h'

private theorem additiveFastDegree_append_left_zero {S : LayerSpec}
    (ν : Fin (LayerTailRequest.left (S := S) 0).dimension → ℕ) :
    additiveFastDegree ((LayerTailRequest.left (S := S) 0).index ν) = additiveFastDegree ν := by
  change (∑ i, (Fin.append (0 : Fin S.left.count → ℕ) ν) i) = ∑ i, ν i
  rw [Fin.sum_univ_add]
  simp

private theorem additiveFastDegree_append_right_zero {S : LayerSpec}
    (ν : Fin (LayerTailRequest.right (S := S) 0).dimension → ℕ) :
    additiveFastDegree ((LayerTailRequest.right (S := S) 0).index ν) = additiveFastDegree ν := by
  change (∑ i, (Fin.append ν (0 : Fin S.right.count → ℕ)) i) = ∑ i, ν i
  rw [Fin.sum_univ_add]
  simp

private theorem index_left_zero_zero (S : LayerSpec) :
    (LayerTailRequest.left (S := S) 0).index 0 = 0 := by
  change Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ) = 0
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp [Fin.append_left]
  · intro j; simp [Fin.append_right]

private theorem index_right_zero_zero (S : LayerSpec) :
    (LayerTailRequest.right (S := S) 0).index 0 = 0 := by
  change Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ) = 0
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp [Fin.append_left]
  · intro j; simp [Fin.append_right]

private theorem transform_zero_at {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) :
    N.transform j 0 x = 0 := by
  have himb : layerImbalance S 0 = 0 := by
    dsimp [layerImbalance, layerRightCharge, layerLeftCharge]
    simp
  exact N.equations.transform_balanced j 0 x hx himb

private theorem norm_fastMonomial_le {n : ℕ} (E : ComplexSpace n) (μ : Fin n → ℕ) {a : ℝ}
    (ha : ‖E‖ ≤ a) :
    ‖fastMonomial E μ‖ ≤ a ^ additiveFastDegree μ := by
  have ha0 : 0 ≤ a := (norm_nonneg E).trans ha
  calc
    ‖fastMonomial E μ‖ = ∏ i, ‖E i‖ ^ μ i := by
      simp only [fastMonomial, norm_prod, norm_pow]
    _ ≤ ∏ i, a ^ μ i := by
      refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _) fun i _ => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm E i).trans ha) _
    _ = a ^ additiveFastDegree μ := by
      rw [Finset.prod_pow_eq_pow_sum]
      rfl

private theorem pow_le_div_mul_pow_of_pos {a R : ℝ} (ha0 : 0 ≤ a) (haR : a ≤ R) (hR : 0 < R)
    (d : ℕ) (hd : 1 ≤ d) :
    a ^ d ≤ (a / R) * R ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [add_comm, pow_succ, pow_succ]
  have : a ^ k ≤ R ^ k := pow_le_pow_left₀ ha0 haR k
  calc
    a ^ (k + 1) = a * a ^ k := by ring
    _ ≤ a * R ^ k := mul_le_mul_of_nonneg_left this ha0
    _ = (a / R) * R ^ (k + 1) := by
      have : R ≠ 0 := hR.ne'
      rw [pow_succ]
      field_simp

private theorem amplitude_room_le_fastRadius {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N) :
    4 * B.amplitude ≤ N.fastRadius := by
  have hr := B.amplitude_room
  have hN : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ N.fastRadius :=
    (min_le_right _ _).trans (min_le_right _ _)
  linarith [B.amplitude_positive]

private theorem norm_transform_term_left_le {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (j : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hE : ‖E‖ ≤ 4 * B.amplitude) (ν : Fin (LayerTailRequest.left (S := S) 0).dimension → ℕ) :
    ‖N.transform j ((LayerTailRequest.left (S := S) 0).index ν) x *
      fastMonomial E ((LayerTailRequest.left 0).index ν)‖ ≤
    (4 * B.amplitude / N.fastRadius) *
      (N.majorant true (.left 0) j ν * N.fastRadius ^ additiveFastDegree ν) := by
  have hBpos := B.amplitude_positive
  have hNfpos := N.fast_positive
  have hE0 : 0 ≤ 4 * B.amplitude := by linarith
  have hER := amplitude_room_le_fastRadius B
  rw [norm_mul]
  by_cases hd : additiveFastDegree ν = 0
  · have hν0 : ν = 0 := eq_zero_of_additiveFastDegree_zero hd
    subst hν0
    have hzero : (LayerTailRequest.left (S := S) 0).index 0 = 0 := index_left_zero_zero S
    have htz : N.transform j 0 x = 0 := transform_zero_at N j x hx
    simp only [hzero, htz, norm_zero, zero_mul]
    have h1 : 0 ≤ 4 * B.amplitude / N.fastRadius := div_nonneg hE0 hNfpos.le
    have h2 : 0 ≤ N.majorant true (.left 0) j 0 := N.majorant_nonnegative true (.left 0) j 0
    have h3 : 0 ≤ N.fastRadius ^ additiveFastDegree (0 : Fin (LayerTailRequest.left (S := S) 0).dimension → ℕ) := by positivity
    positivity
  · have hd1 : 1 ≤ additiveFastDegree ν := by omega
    have hmaj : ‖N.transform j ((LayerTailRequest.left 0).index ν) x‖ ≤
        N.majorant true (.left 0) j ν := by
      have := N.majorizes true (.left 0) j ν x hx
      simpa only [ite_true] using this
    have hmono : ‖fastMonomial E ((LayerTailRequest.left 0).index ν)‖ ≤
        (4 * B.amplitude / N.fastRadius) * N.fastRadius ^ additiveFastDegree ν := by
      calc
        ‖fastMonomial E ((LayerTailRequest.left 0).index ν)‖
          ≤ (4 * B.amplitude) ^ additiveFastDegree ((LayerTailRequest.left 0).index ν) :=
            norm_fastMonomial_le E _ hE
        _ = (4 * B.amplitude) ^ additiveFastDegree ν := by
            rw [additiveFastDegree_append_left_zero]
        _ ≤ (4 * B.amplitude / N.fastRadius) * N.fastRadius ^ additiveFastDegree ν :=
            pow_le_div_mul_pow_of_pos hE0 hER hNfpos _ hd1
    calc
      ‖N.transform j ((LayerTailRequest.left 0).index ν) x‖ *
        ‖fastMonomial E ((LayerTailRequest.left 0).index ν)‖
        ≤ N.majorant true (.left 0) j ν *
          ((4 * B.amplitude / N.fastRadius) * N.fastRadius ^ additiveFastDegree ν) :=
            mul_le_mul hmaj hmono (norm_nonneg _) (N.majorant_nonnegative true (.left 0) j ν)
      _ = (4 * B.amplitude / N.fastRadius) *
          (N.majorant true (.left 0) j ν * N.fastRadius ^ additiveFastDegree ν) := by ring

private theorem norm_transform_term_right_le {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (j : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hE : ‖E‖ ≤ 4 * B.amplitude) (ν : Fin (LayerTailRequest.right (S := S) 0).dimension → ℕ) :
    ‖N.transform j ((LayerTailRequest.right (S := S) 0).index ν) x *
      fastMonomial E ((LayerTailRequest.right 0).index ν)‖ ≤
    (4 * B.amplitude / N.fastRadius) *
      (N.majorant true (.right 0) j ν * N.fastRadius ^ additiveFastDegree ν) := by
  have hBpos := B.amplitude_positive
  have hNfpos := N.fast_positive
  have hE0 : 0 ≤ 4 * B.amplitude := by linarith
  have hER := amplitude_room_le_fastRadius B
  rw [norm_mul]
  by_cases hd : additiveFastDegree ν = 0
  · have hν0 : ν = 0 := eq_zero_of_additiveFastDegree_zero hd
    subst hν0
    have hzero : (LayerTailRequest.right (S := S) 0).index 0 = 0 := index_right_zero_zero S
    have htz : N.transform j 0 x = 0 := transform_zero_at N j x hx
    simp only [hzero, htz, norm_zero, zero_mul]
    have h1 : 0 ≤ 4 * B.amplitude / N.fastRadius := div_nonneg hE0 hNfpos.le
    have h2 : 0 ≤ N.majorant true (.right 0) j 0 := N.majorant_nonnegative true (.right 0) j 0
    have h3 : 0 ≤ N.fastRadius ^ additiveFastDegree (0 : Fin (LayerTailRequest.right (S := S) 0).dimension → ℕ) := by positivity
    positivity
  · have hd1 : 1 ≤ additiveFastDegree ν := by omega
    have hmaj : ‖N.transform j ((LayerTailRequest.right 0).index ν) x‖ ≤
        N.majorant true (.right 0) j ν := by
      have := N.majorizes true (.right 0) j ν x hx
      simpa only [ite_true] using this
    have hmono : ‖fastMonomial E ((LayerTailRequest.right 0).index ν)‖ ≤
        (4 * B.amplitude / N.fastRadius) * N.fastRadius ^ additiveFastDegree ν := by
      calc
        ‖fastMonomial E ((LayerTailRequest.right 0).index ν)‖
          ≤ (4 * B.amplitude) ^ additiveFastDegree ((LayerTailRequest.right 0).index ν) :=
            norm_fastMonomial_le E _ hE
        _ = (4 * B.amplitude) ^ additiveFastDegree ν := by
            rw [additiveFastDegree_append_right_zero]
        _ ≤ (4 * B.amplitude / N.fastRadius) * N.fastRadius ^ additiveFastDegree ν :=
            pow_le_div_mul_pow_of_pos hE0 hER hNfpos _ hd1
    calc
      ‖N.transform j ((LayerTailRequest.right 0).index ν) x‖ *
        ‖fastMonomial E ((LayerTailRequest.right 0).index ν)‖
        ≤ N.majorant true (.right 0) j ν *
          ((4 * B.amplitude / N.fastRadius) * N.fastRadius ^ additiveFastDegree ν) :=
            mul_le_mul hmaj hmono (norm_nonneg _) (N.majorant_nonnegative true (.right 0) j ν)
      _ = (4 * B.amplitude / N.fastRadius) *
          (N.majorant true (.right 0) j ν * N.fastRadius ^ additiveFastDegree ν) := by ring

private theorem summable_transform_term_left {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (j : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hE : ‖E‖ ≤ 4 * B.amplitude) :
    Summable (fun ν : Fin (LayerTailRequest.left (S := S) 0).dimension → ℕ =>
      N.transform j ((LayerTailRequest.left (S := S) 0).index ν) x *
        fastMonomial E ((LayerTailRequest.left 0).index ν)) :=
  Summable.of_norm_bounded ((N.summable true (.left 0) j).mul_left _)
    (fun ν => norm_transform_term_left_le B j x E hx hE ν)

private theorem summable_transform_term_right {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (j : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hE : ‖E‖ ≤ 4 * B.amplitude) :
    Summable (fun ν : Fin (LayerTailRequest.right (S := S) 0).dimension → ℕ =>
      N.transform j ((LayerTailRequest.right (S := S) 0).index ν) x *
        fastMonomial E ((LayerTailRequest.right 0).index ν)) :=
  Summable.of_norm_bounded ((N.summable true (.right 0) j).mul_left _)
    (fun ν => norm_transform_term_right_le B j x E hx hE ν)

private theorem norm_tsum_transform_left_le {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (j : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hE : ‖E‖ ≤ 4 * B.amplitude) :
    ‖∑' ν : Fin (LayerTailRequest.left (S := S) 0).dimension → ℕ,
      N.transform j ((LayerTailRequest.left (S := S) 0).index ν) x *
        fastMonomial E ((LayerTailRequest.left 0).index ν)‖ ≤
    (4 * B.amplitude / N.fastRadius) * (N.constant true (.left 0) ^ (j + 1) * (j.factorial : ℝ)) := by
  have hs := summable_transform_term_left B j x E hx hE
  have hmaj_sum := N.summable true (.left 0) j
  have hbound := norm_tsum_le_tsum_norm hs.norm
  have hterm_le : ∀ ν, ‖N.transform j ((LayerTailRequest.left (S := S) 0).index ν) x *
      fastMonomial E ((LayerTailRequest.left 0).index ν)‖ ≤
    (4 * B.amplitude / N.fastRadius) *
      (N.majorant true (.left 0) j ν * N.fastRadius ^ additiveFastDegree ν) :=
    norm_transform_term_left_le B j x E hx hE
  have hsum_le := Summable.tsum_le_tsum hterm_le hs.norm (hmaj_sum.mul_left _)
  rw [tsum_mul_left] at hsum_le
  have hgev := N.gevrey true (.left 0) j
  have hCnonneg : 0 ≤ 4 * B.amplitude / N.fastRadius := by
    have := B.amplitude_positive
    have := N.fast_positive
    positivity
  calc
    ‖∑' ν, N.transform j ((LayerTailRequest.left (S := S) 0).index ν) x *
      fastMonomial E ((LayerTailRequest.left 0).index ν)‖
      ≤ ∑' ν, ‖N.transform j ((LayerTailRequest.left (S := S) 0).index ν) x *
        fastMonomial E ((LayerTailRequest.left 0).index ν)‖ := hbound
    _ ≤ (4 * B.amplitude / N.fastRadius) *
        ∑' ν, N.majorant true (.left 0) j ν * N.fastRadius ^ additiveFastDegree ν := hsum_le
    _ ≤ (4 * B.amplitude / N.fastRadius) *
        (N.constant true (.left 0) ^ (j + 1) * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hgev hCnonneg

private theorem norm_tsum_transform_right_le {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (j : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hE : ‖E‖ ≤ 4 * B.amplitude) :
    ‖∑' ν : Fin (LayerTailRequest.right (S := S) 0).dimension → ℕ,
      N.transform j ((LayerTailRequest.right (S := S) 0).index ν) x *
        fastMonomial E ((LayerTailRequest.right 0).index ν)‖ ≤
    (4 * B.amplitude / N.fastRadius) * (N.constant true (.right 0) ^ (j + 1) * (j.factorial : ℝ)) := by
  have hs := summable_transform_term_right B j x E hx hE
  have hmaj_sum := N.summable true (.right 0) j
  have hbound := norm_tsum_le_tsum_norm hs.norm
  have hterm_le : ∀ ν, ‖N.transform j ((LayerTailRequest.right (S := S) 0).index ν) x *
      fastMonomial E ((LayerTailRequest.right 0).index ν)‖ ≤
    (4 * B.amplitude / N.fastRadius) *
      (N.majorant true (.right 0) j ν * N.fastRadius ^ additiveFastDegree ν) :=
    norm_transform_term_right_le B j x E hx hE
  have hsum_le := Summable.tsum_le_tsum hterm_le hs.norm (hmaj_sum.mul_left _)
  rw [tsum_mul_left] at hsum_le
  have hgev := N.gevrey true (.right 0) j
  have hCnonneg : 0 ≤ 4 * B.amplitude / N.fastRadius := by
    have := B.amplitude_positive
    have := N.fast_positive
    positivity
  calc
    ‖∑' ν, N.transform j ((LayerTailRequest.right (S := S) 0).index ν) x *
      fastMonomial E ((LayerTailRequest.right 0).index ν)‖
      ≤ ∑' ν, ‖N.transform j ((LayerTailRequest.right (S := S) 0).index ν) x *
        fastMonomial E ((LayerTailRequest.right 0).index ν)‖ := hbound
    _ ≤ (4 * B.amplitude / N.fastRadius) *
        ∑' ν, N.majorant true (.right 0) j ν * N.fastRadius ^ additiveFastDegree ν := hsum_le
    _ ≤ (4 * B.amplitude / N.fastRadius) *
        (N.constant true (.right 0) ^ (j + 1) * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hgev hCnonneg

def pureTermLeft {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) (μ : LayerFastIndex S) : ℂ :=
  if (∀ i, μ (Fin.castAdd S.right.count i) = 0) then N.transform j μ x * fastMonomial E μ else 0

def pureTermRight {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) (μ : LayerFastIndex S) : ℂ :=
  if (∀ i, μ (Fin.natAdd S.left.count i) = 0) then N.transform j μ x * fastMonomial E μ else 0

private theorem pure_term_decomp {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (μ : LayerFastIndex S) :
    (if chargePure S μ then N.transform j μ x * fastMonomial E μ else 0) =
      pureTermLeft N j x E μ + pureTermRight N j x E μ := by
  unfold pureTermLeft pureTermRight chargePure
  by_cases hL : ∀ i, μ (Fin.castAdd S.right.count i) = 0 <;>
    by_cases hR : ∀ i, μ (Fin.natAdd S.left.count i) = 0
  · have h0 : μ = 0 := by
      ext i
      change μ i = 0
      refine Fin.addCases ?_ ?_ i
      · intro k; exact hL k
      · intro k; exact hR k
    have htz : N.transform j 0 x = 0 := transform_zero_at N j x hx
    subst h0
    simp [htz]
  · simp [hL, hR]
  · simp [hL, hR]
  · simp [hL, hR]

private theorem pureTermLeft_apply_index {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S))
    (ν : Fin (LayerTailRequest.left (S := S) 0).dimension → ℕ) :
    pureTermLeft N j x E ((LayerTailRequest.left (S := S) 0).index ν) =
      N.transform j ((LayerTailRequest.left 0).index ν) x *
        fastMonomial E ((LayerTailRequest.left 0).index ν) := by
  unfold pureTermLeft
  have hL : ∀ i, (LayerTailRequest.left (S := S) 0).index ν (Fin.castAdd S.right.count i) = 0 := by
    intro i
    change (Fin.append (0 : Fin S.left.count → ℕ) ν)
      (Fin.castAdd (LayerTailRequest.left (S := S) 0).dimension i) = 0
    rw [Fin.append_left]
    rfl
  simp [hL]

private theorem pureTermRight_apply_index {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S))
    (ν : Fin (LayerTailRequest.right (S := S) 0).dimension → ℕ) :
    pureTermRight N j x E ((LayerTailRequest.right (S := S) 0).index ν) =
      N.transform j ((LayerTailRequest.right 0).index ν) x *
        fastMonomial E ((LayerTailRequest.right 0).index ν) := by
  unfold pureTermRight
  have hR : ∀ i, (LayerTailRequest.right (S := S) 0).index ν (Fin.natAdd S.left.count i) = 0 := by
    intro i
    change (Fin.append ν (0 : Fin S.right.count → ℕ))
      (Fin.natAdd (LayerTailRequest.right (S := S) 0).dimension i) = 0
    rw [Fin.append_right]
    rfl
  simp [hR]

private theorem pureTermLeft_eq_zero_of_not_mem_range {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) (μ : LayerFastIndex S)
    (hμ : μ ∉ Set.range ((LayerTailRequest.left (S := S) 0).index)) :
    pureTermLeft N j x E μ = 0 := by
  unfold pureTermLeft
  split_ifs with h
  · exfalso
    apply hμ
    refine ⟨fun i => μ (Fin.natAdd S.left.count i), ?_⟩
    change Fin.append 0 (fun i => μ (Fin.natAdd S.left.count i)) = μ
    have hcast : (fun i => μ (Fin.castAdd S.right.count i)) = 0 := funext h
    rw [← hcast]
    exact Fin.append_castAdd_natAdd
  · rfl

private theorem pureTermRight_eq_zero_of_not_mem_range {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) (μ : LayerFastIndex S)
    (hμ : μ ∉ Set.range ((LayerTailRequest.right (S := S) 0).index)) :
    pureTermRight N j x E μ = 0 := by
  unfold pureTermRight
  split_ifs with h
  · exfalso
    apply hμ
    refine ⟨fun i => μ (Fin.castAdd S.right.count i), ?_⟩
    change Fin.append (fun i => μ (Fin.castAdd S.right.count i)) 0 = μ
    have hnat : (fun i => μ (Fin.natAdd S.left.count i)) = 0 := funext h
    rw [← hnat]
    exact Fin.append_castAdd_natAdd
  · rfl

private theorem summable_pureTermLeft {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (j : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hE : ‖E‖ ≤ 4 * B.amplitude) :
    Summable (pureTermLeft N j x E) := by
  have hinj := index_left_zero_injective S
  have hzero := pureTermLeft_eq_zero_of_not_mem_range N j x E
  rw [← hinj.summable_iff hzero]
  have heq : (pureTermLeft N j x E ∘ (LayerTailRequest.left 0).index) =
      fun ν => N.transform j ((LayerTailRequest.left 0).index ν) x *
        fastMonomial E ((LayerTailRequest.left 0).index ν) := by
    ext ν
    exact pureTermLeft_apply_index N j x E ν
  rw [heq]
  exact summable_transform_term_left B j x E hx hE

private theorem summable_pureTermRight {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (j : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hE : ‖E‖ ≤ 4 * B.amplitude) :
    Summable (pureTermRight N j x E) := by
  have hinj := index_right_zero_injective S
  have hzero := pureTermRight_eq_zero_of_not_mem_range N j x E
  rw [← hinj.summable_iff hzero]
  have heq : (pureTermRight N j x E ∘ (LayerTailRequest.right 0).index) =
      fun ν => N.transform j ((LayerTailRequest.right 0).index ν) x *
        fastMonomial E ((LayerTailRequest.right 0).index ν) := by
    ext ν
    exact pureTermRight_apply_index N j x E ν
  rw [heq]
  exact summable_transform_term_right B j x E hx hE

private theorem tsum_pureTermLeft_eq {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) :
    (∑' μ, pureTermLeft N j x E μ) =
      ∑' ν : Fin (LayerTailRequest.left (S := S) 0).dimension → ℕ,
        N.transform j ((LayerTailRequest.left 0).index ν) x *
          fastMonomial E ((LayerTailRequest.left 0).index ν) := by
  have hinj := index_left_zero_injective S
  have hsupp : Function.support (pureTermLeft N j x E) ⊆
      Set.range ((LayerTailRequest.left 0).index) := by
    intro μ hμ
    by_contra hrange
    exact hμ (pureTermLeft_eq_zero_of_not_mem_range N j x E μ hrange)
  rw [← Function.Injective.tsum_eq hinj hsupp]
  congr 1
  ext ν
  exact pureTermLeft_apply_index N j x E ν

private theorem tsum_pureTermRight_eq {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) :
    (∑' μ, pureTermRight N j x E μ) =
      ∑' ν : Fin (LayerTailRequest.right (S := S) 0).dimension → ℕ,
        N.transform j ((LayerTailRequest.right 0).index ν) x *
          fastMonomial E ((LayerTailRequest.right 0).index ν) := by
  have hinj := index_right_zero_injective S
  have hsupp : Function.support (pureTermRight N j x E) ⊆
      Set.range ((LayerTailRequest.right 0).index) := by
    intro μ hμ
    by_contra hrange
    exact hμ (pureTermRight_eq_zero_of_not_mem_range N j x E μ hrange)
  rw [← Function.Injective.tsum_eq hinj hsupp]
  congr 1
  ext ν
  exact pureTermRight_apply_index N j x E ν

private theorem norm_pure_slice_le {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (j : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hE : ‖E‖ ≤ 4 * B.amplitude) :
    ‖∑' μ : LayerFastIndex S, if chargePure S μ then N.transform j μ x * fastMonomial E μ else 0‖ ≤
      (4 * B.amplitude / N.fastRadius) *
        (N.constant true (.left 0) ^ (j + 1) + N.constant true (.right 0) ^ (j + 1)) *
          (j.factorial : ℝ) := by
  have hdecomp : (fun μ => if chargePure S μ then N.transform j μ x * fastMonomial E μ else 0) =
      fun μ => pureTermLeft N j x E μ + pureTermRight N j x E μ := by
    ext μ
    exact pure_term_decomp N j x E hx μ
  rw [hdecomp]
  have hsL := summable_pureTermLeft B j x E hx hE
  have hsR := summable_pureTermRight B j x E hx hE
  rw [hsL.tsum_add hsR]
  rw [tsum_pureTermLeft_eq N j x E, tsum_pureTermRight_eq N j x E]
  have hboundL := norm_tsum_transform_left_le B j x E hx hE
  have hboundR := norm_tsum_transform_right_le B j x E hx hE
  calc
    ‖(∑' ν, N.transform j ((LayerTailRequest.left 0).index ν) x *
        fastMonomial E ((LayerTailRequest.left 0).index ν)) +
      (∑' ν, N.transform j ((LayerTailRequest.right 0).index ν) x *
        fastMonomial E ((LayerTailRequest.right 0).index ν))‖
      ≤ ‖∑' ν, N.transform j ((LayerTailRequest.left 0).index ν) x *
          fastMonomial E ((LayerTailRequest.left 0).index ν)‖ +
        ‖∑' ν, N.transform j ((LayerTailRequest.right 0).index ν) x *
          fastMonomial E ((LayerTailRequest.right 0).index ν)‖ := norm_add_le _ _
    _ ≤ (4 * B.amplitude / N.fastRadius) * (N.constant true (.left 0) ^ (j + 1) * (j.factorial : ℝ)) +
        (4 * B.amplitude / N.fastRadius) * (N.constant true (.right 0) ^ (j + 1) * (j.factorial : ℝ)) :=
          add_le_add hboundL hboundR
    _ = (4 * B.amplitude / N.fastRadius) *
        (N.constant true (.left 0) ^ (j + 1) + N.constant true (.right 0) ^ (j + 1)) *
          (j.factorial : ℝ) := by ring

private theorem factorial_le_pow_of_le {j J : ℕ} (hj : j ≤ J) :
    j.factorial ≤ (J + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ J := Nat.le_of_succ_le hj
    have ih' := ih hj'
    have hsucc : j + 1 ≤ J + 1 := Nat.succ_le_succ hj'
    calc
      (j + 1).factorial = (j + 1) * j.factorial := rfl
      _ ≤ (J + 1) * (J + 1) ^ j := mul_le_mul hsucc ih' (Nat.zero_le _) (Nat.zero_le _)
      _ = (J + 1) ^ (j + 1) := (pow_succ' (J + 1) j).symm

private theorem norm_pow_mul_factorial_le {j J : ℕ} (hj : j < J) {h : ℂ} {δ : ℝ}
    (hh : ‖h‖ * (J + 1) ≤ 2 * δ) :
    ‖h‖ ^ j * (j.factorial : ℝ) ≤ (2 * δ) ^ j := by
  have hfac : (j.factorial : ℝ) ≤ ((J + 1 : ℝ) ^ j) := by
    exact_mod_cast factorial_le_pow_of_le (Nat.le_of_lt hj)
  have hpos : 0 ≤ ‖h‖ := norm_nonneg _
  calc
    ‖h‖ ^ j * (j.factorial : ℝ) ≤ ‖h‖ ^ j * ((J + 1 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left hfac (pow_nonneg hpos _)
    _ = (‖h‖ * (J + 1 : ℝ)) ^ j := by rw [← mul_pow]
    _ ≤ (2 * δ) ^ j := by
      have : 0 ≤ ‖h‖ * (J + 1 : ℝ) := by positivity
      exact pow_le_pow_left₀ this hh j

private theorem sum_geometric_range_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (J : ℕ) :
    ∑ j ∈ Finset.range J, r ^ j ≤ 2 := by
  have hr1 : r < 1 := hr.trans_lt (by norm_num)
  have hsum : Summable (fun j : ℕ => r ^ j) := summable_geometric_of_lt_one hr0 hr1
  have hpos1 : 0 < 1 - (1 / 2 : ℝ) := by norm_num
  have hpos2 : 0 < 1 - r := by linarith
  have hsub : 1 - (1 / 2 : ℝ) ≤ 1 - r := by linarith
  calc
    ∑ j ∈ Finset.range J, r ^ j ≤ ∑' j : ℕ, r ^ j :=
      hsum.sum_le_tsum (Finset.range J) (fun _ _ => pow_nonneg hr0 _)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
    _ ≤ (1 - (1 / 2 : ℝ))⁻¹ := (inv_le_inv₀ hpos2 hpos1).mpr hsub
    _ = 2 := by norm_num

/-- The pure one-side tails of the reduced transform are small on the fast disk of four times the library amplitude, uniformly in the slow order for inverse clocks of size proportional to the inverse order. -/
theorem chargePureTransform_le {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : ℕ) (x : OneRatePoint S.ordinaryDimension)
      (E : ComplexSpace (layerFastDimension S)) (h : ℂ),
      x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
        (4 * N.stateRadius) (4 * N.parameterRadius) →
      ‖E‖ < 4 * B.amplitude → ‖h‖ * (J + 1) ≤ 2 * δ →
      ‖chargePureTransform N J x E h‖ ≤ N.stateRadius / 16 := by
  set CL := N.constant true (.left 0)
  set CR := N.constant true (.right 0)
  have hCLpos : 0 < CL := N.constant_positive true (.left 0)
  have hCRpos : 0 < CR := N.constant_positive true (.right 0)
  have hCsum_pos : 0 < CL + CR := add_pos hCLpos hCRpos
  have hNfpos : 0 < N.fastRadius := N.fast_positive
  have hNspos : 0 < N.stateRadius := N.state_positive
  have hBpos : 0 < B.amplitude := B.amplitude_positive
  set δ := 1 / (4 * (CL + CR))
  have hδpos : 0 < δ := by positivity
  refine ⟨δ, hδpos, ?_⟩
  intro J x E h hx hE hh
  have hEle : ‖E‖ ≤ 4 * B.amplitude := hE.le
  unfold chargePureTransform
  have hnorm_sum : ‖∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
      if chargePure S μ then N.transform j μ x * fastMonomial E μ else 0‖ ≤
    ∑ j ∈ Finset.range J, ‖h ^ j * ∑' μ : LayerFastIndex S,
      if chargePure S μ then N.transform j μ x * fastMonomial E μ else 0‖ :=
    norm_sum_le _ _
  have hterm_le : ∀ j ∈ Finset.range J,
      ‖h ^ j * ∑' μ : LayerFastIndex S,
        if chargePure S μ then N.transform j μ x * fastMonomial E μ else 0‖ ≤
      (4 * B.amplitude / N.fastRadius) *
        (CL * (2 * δ * CL) ^ j + CR * (2 * δ * CR) ^ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [norm_mul, norm_pow]
    have hslice := norm_pure_slice_le B j x E hx hEle
    have hfac := norm_pow_mul_factorial_le hj hh
    have hCnonneg : 0 ≤ 4 * B.amplitude / N.fastRadius := by positivity
    calc
      ‖h‖ ^ j * ‖∑' μ, if chargePure S μ then N.transform j μ x * fastMonomial E μ else 0‖
        ≤ ‖h‖ ^ j * ((4 * B.amplitude / N.fastRadius) * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hslice (by positivity)
      _ = (4 * B.amplitude / N.fastRadius) * (‖h‖ ^ j * (j.factorial : ℝ)) * (CL ^ (j + 1) + CR ^ (j + 1)) := by ring
      _ ≤ (4 * B.amplitude / N.fastRadius) * (2 * δ) ^ j * (CL ^ (j + 1) + CR ^ (j + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hfac hCnonneg
      _ = (4 * B.amplitude / N.fastRadius) *
          (CL * (2 * δ * CL) ^ j + CR * (2 * δ * CR) ^ j) := by
          rw [pow_succ' CL j, pow_succ' CR j, mul_pow (2 * δ) CL j, mul_pow (2 * δ) CR j]
          ring
  have hsum_bound : (∑ j ∈ Finset.range J, ‖h ^ j * ∑' μ : LayerFastIndex S,
      if chargePure S μ then N.transform j μ x * fastMonomial E μ else 0‖) ≤
    ∑ j ∈ Finset.range J, ((4 * B.amplitude / N.fastRadius) *
      (CL * (2 * δ * CL) ^ j + CR * (2 * δ * CR) ^ j)) :=
    Finset.sum_le_sum hterm_le
  rw [← Finset.mul_sum] at hsum_bound
  have hsplit : (∑ j ∈ Finset.range J, (CL * (2 * δ * CL) ^ j + CR * (2 * δ * CR) ^ j)) =
      CL * (∑ j ∈ Finset.range J, (2 * δ * CL) ^ j) +
      CR * (∑ j ∈ Finset.range J, (2 * δ * CR) ^ j) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit] at hsum_bound
  have hrL0 : 0 ≤ 2 * δ * CL := by positivity
  have hrR0 : 0 ≤ 2 * δ * CR := by positivity
  have hrL_le : 2 * δ * CL ≤ 1 / 2 := by
    dsimp [δ]
    have : 2 * (1 / (4 * (CL + CR))) * CL = CL / (2 * (CL + CR)) := by
      have : CL + CR ≠ 0 := hCsum_pos.ne'
      field_simp
      ring
    rw [this]
    have h1 : CL ≤ CL + CR := by linarith
    have h2 : 0 < 2 * (CL + CR) := by positivity
    rw [div_le_iff₀ h2]
    linarith
  have hrR_le : 2 * δ * CR ≤ 1 / 2 := by
    dsimp [δ]
    have : 2 * (1 / (4 * (CL + CR))) * CR = CR / (2 * (CL + CR)) := by
      have : CL + CR ≠ 0 := hCsum_pos.ne'
      field_simp
      ring
    rw [this]
    have h1 : CR ≤ CL + CR := by linarith
    have h2 : 0 < 2 * (CL + CR) := by positivity
    rw [div_le_iff₀ h2]
    linarith
  have hgeomL := sum_geometric_range_le_two hrL0 hrL_le J
  have hgeomR := sum_geometric_range_le_two hrR0 hrR_le J
  have hinner_le : CL * (∑ j ∈ Finset.range J, (2 * δ * CL) ^ j) +
      CR * (∑ j ∈ Finset.range J, (2 * δ * CR) ^ j) ≤ 2 * (CL + CR) := by
    calc
      CL * (∑ j ∈ Finset.range J, (2 * δ * CL) ^ j) +
      CR * (∑ j ∈ Finset.range J, (2 * δ * CR) ^ j)
        ≤ CL * 2 + CR * 2 := add_le_add (mul_le_mul_of_nonneg_left hgeomL hCLpos.le)
                                         (mul_le_mul_of_nonneg_left hgeomR hCRpos.le)
      _ = 2 * (CL + CR) := by ring
  have htotal_le : (4 * B.amplitude / N.fastRadius) *
      (CL * (∑ j ∈ Finset.range J, (2 * δ * CL) ^ j) +
       CR * (∑ j ∈ Finset.range J, (2 * δ * CR) ^ j)) ≤
      8 * (B.amplitude / N.fastRadius) * (CL + CR) := by
    calc
      (4 * B.amplitude / N.fastRadius) *
        (CL * (∑ j ∈ Finset.range J, (2 * δ * CL) ^ j) +
         CR * (∑ j ∈ Finset.range J, (2 * δ * CR) ^ j))
        ≤ (4 * B.amplitude / N.fastRadius) * (2 * (CL + CR)) :=
          mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ = 8 * (B.amplitude / N.fastRadius) * (CL + CR) := by ring
  have hB_le : B.amplitude ≤ N.stateRadius * N.fastRadius /
      (256 * (1 + CL + CR)) :=
    hB.trans (min_le_right _ _)
  have hfinal_le : 8 * (B.amplitude / N.fastRadius) * (CL + CR) ≤ N.stateRadius / 16 := by
    have hdenom : 0 < 256 * (1 + CL + CR) := by positivity
    have hmul : B.amplitude * (256 * (1 + CL + CR)) ≤ N.stateRadius * N.fastRadius :=
      (le_div_iff₀ hdenom).mp hB_le
    have h1 : 8 * (B.amplitude / N.fastRadius) * (CL + CR) ≤ N.stateRadius / 32 := by
      have hC_le : CL + CR ≤ 1 + CL + CR := by linarith
      have : 8 * (B.amplitude / N.fastRadius) * (CL + CR) =
          (B.amplitude * (CL + CR)) * (8 / N.fastRadius) := by ring
      rw [this]
      have h2 : B.amplitude * (CL + CR) * 256 ≤ N.stateRadius * N.fastRadius := by
        calc
          B.amplitude * (CL + CR) * 256
            ≤ B.amplitude * (1 + CL + CR) * 256 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hC_le hBpos.le
          _ = B.amplitude * (256 * (1 + CL + CR)) := by ring
          _ ≤ N.stateRadius * N.fastRadius := hmul
      have h3 : B.amplitude * (CL + CR) ≤ (N.stateRadius * N.fastRadius) / 256 := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      calc
        (B.amplitude * (CL + CR)) * (8 / N.fastRadius)
          ≤ ((N.stateRadius * N.fastRadius) / 256) * (8 / N.fastRadius) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = N.stateRadius / 32 := by
            have : N.fastRadius ≠ 0 := hNfpos.ne'
            field_simp
            ring
    linarith
  exact hnorm_sum.trans (hsum_bound.trans (htotal_le.trans hfinal_le))

end Hilbert16.OneRateLayers
