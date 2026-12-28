import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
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
import Hilbert16.OneRateLayers.ChargeStripBasics
import Hilbert16.OneRateLayers.EndpointTransformBasics
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.DriftBounds
import Hilbert16.OneRateLayers.Pending.EndpointTransformBounds
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The left-endpoint charge strip
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem retained_transform_majorant_bound {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius),
      ∀ c : LayerFastIndex S → ℝ, (∀ μ, 0 ≤ c μ) →
        (∀ μ, c μ ≤ N.fastRadius ^ additiveFastDegree μ) →
        Summable (fun μ : LayerFastIndex S => if chargeRetained S K μ then
          ‖N.transform j μ x‖ * c μ else 0) ∧
        (∑' μ : LayerFastIndex S, if chargeRetained S K μ then
          ‖N.transform j μ x‖ * c μ else 0) ≤ C := by
  classical
  let leftPart : LayerFastIndex S → (Fin S.left.count → ℕ) :=
    fun μ i => μ (Fin.castAdd S.right.count i)
  let rightPart : LayerFastIndex S → (Fin S.right.count → ℕ) :=
    fun μ i => μ (Fin.natAdd S.left.count i)
  let leftMajorant : (Fin S.left.count → Fin (K + 1)) →
      (Fin S.right.count → ℕ) → ℝ := fun a ν =>
    N.majorant true (.left (fun i => (a i).val)) j ν
  let rightMajorant : (Fin S.right.count → Fin (K + 1)) →
      (Fin S.left.count → ℕ) → ℝ := fun a ν =>
    N.majorant true (.right (fun i => (a i).val)) j ν
  let leftTail : (Fin S.left.count → Fin (K + 1)) → LayerFastIndex S → ℝ :=
    fun a μ => if leftPart μ = fun i => (a i).val then
      leftMajorant a (rightPart μ) * N.fastRadius ^ additiveFastDegree μ else 0
  let rightTail : (Fin S.right.count → Fin (K + 1)) → LayerFastIndex S → ℝ :=
    fun a μ => if rightPart μ = fun i => (a i).val then
      rightMajorant a (leftPart μ) * N.fastRadius ^ additiveFastDegree μ else 0
  let leftEnvelope : LayerFastIndex S → ℝ := fun μ =>
    ∑ a : (Fin S.left.count → Fin (K + 1)), leftTail a μ
  let rightEnvelope : LayerFastIndex S → ℝ := fun μ =>
    ∑ a : (Fin S.right.count → Fin (K + 1)), rightTail a μ
  have hsplit (μ : LayerFastIndex S) : Fin.append (leftPart μ) (rightPart μ) = μ := by
    exact Fin.append_castAdd_natAdd
  have hleftTailData (a : Fin S.left.count → Fin (K + 1)) :
      Summable (leftTail a) ∧
        (∑' μ, leftTail a μ) ≤
          N.fastRadius ^ additiveFastDegree (fun i => (a i).val) *
            (N.constant true (.left (fun i => (a i).val)) ^ (j + 1) * (j.factorial : ℝ)) := by
    let m : Fin S.left.count → ℕ := fun i => (a i).val
    let embed : (Fin S.right.count → ℕ) → LayerFastIndex S := fun ν => Fin.append m ν
    have hinj : Function.Injective embed := by
      intro ν ν' h
      funext i
      simpa [embed, Fin.append_right] using congrFun h (Fin.natAdd S.left.count i)
    have hzero : ∀ μ ∉ Set.range embed, leftTail a μ = 0 := by
      intro μ hμ
      have hne : leftPart μ ≠ m := by
        intro heq
        apply hμ
        refine ⟨rightPart μ, ?_⟩
        change Fin.append m (rightPart μ) = μ
        rw [← heq]
        exact hsplit μ
      simp [leftTail, m, hne]
    have hsupp : Function.support (leftTail a) ⊆ Set.range embed := by
      intro μ hμ
      by_contra hrange
      exact hμ (hzero μ hrange)
    have hcomp : (fun ν : Fin S.right.count → ℕ => leftTail a (embed ν)) =
        (fun ν => N.fastRadius ^ additiveFastDegree m *
          (leftMajorant a ν * N.fastRadius ^ additiveFastDegree ν)) := by
      funext ν
      have hleft : leftPart (embed ν) = fun i => (a i).val := by
        funext i
        simp [leftPart, embed, m, Fin.append_left]
      have hright : rightPart (embed ν) = ν := by
        funext i
        simp [rightPart, embed, Fin.append_right]
      simp only [leftTail, if_pos hleft]
      rw [hright]
      simp only [embed, layerFastDimension]
      rw [EndpointBasics.additiveFastDegree_append, pow_add]
      ring
    have htail : Summable (fun ν : Fin S.right.count → ℕ =>
        leftMajorant a ν * N.fastRadius ^ additiveFastDegree ν) := by
      simpa [leftMajorant, m, LayerTailRequest.dimension] using
        (N.summable true (.left m) j)
    have hcompSummable : Summable (fun ν => leftTail a (embed ν)) := by
      rw [hcomp]
      exact htail.mul_left (N.fastRadius ^ additiveFastDegree m)
    have hmass : (∑' μ, leftTail a μ) =
        N.fastRadius ^ additiveFastDegree m *
          ∑' ν : Fin S.right.count → ℕ,
            leftMajorant a ν * N.fastRadius ^ additiveFastDegree ν := by
      rw [← Function.Injective.tsum_eq hinj hsupp, hcomp, tsum_mul_left]
    have hmassBound : (∑' μ, leftTail a μ) ≤
        N.fastRadius ^ additiveFastDegree m *
          (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ)) := by
      rw [hmass]
      exact mul_le_mul_of_nonneg_left (N.gevrey true (.left m) j)
        (pow_nonneg N.fast_positive.le _)
    exact ⟨(Function.Injective.summable_iff hinj hzero).mp hcompSummable, by
      simpa [m] using hmassBound⟩
  have hrightTailData (a : Fin S.right.count → Fin (K + 1)) :
      Summable (rightTail a) ∧
        (∑' μ, rightTail a μ) ≤
          N.fastRadius ^ additiveFastDegree (fun i => (a i).val) *
            (N.constant true (.right (fun i => (a i).val)) ^ (j + 1) * (j.factorial : ℝ)) := by
    let m : Fin S.right.count → ℕ := fun i => (a i).val
    let embed : (Fin S.left.count → ℕ) → LayerFastIndex S := fun ν => Fin.append ν m
    have hinj : Function.Injective embed := by
      intro ν ν' h
      funext i
      simpa [embed, Fin.append_left] using congrFun h (Fin.castAdd S.right.count i)
    have hzero : ∀ μ ∉ Set.range embed, rightTail a μ = 0 := by
      intro μ hμ
      have hne : rightPart μ ≠ m := by
        intro heq
        apply hμ
        refine ⟨leftPart μ, ?_⟩
        change Fin.append (leftPart μ) m = μ
        rw [← heq]
        exact hsplit μ
      simp [rightTail, m, hne]
    have hsupp : Function.support (rightTail a) ⊆ Set.range embed := by
      intro μ hμ
      by_contra hrange
      exact hμ (hzero μ hrange)
    have hcomp : (fun ν : Fin S.left.count → ℕ => rightTail a (embed ν)) =
        (fun ν => N.fastRadius ^ additiveFastDegree m *
          (rightMajorant a ν * N.fastRadius ^ additiveFastDegree ν)) := by
      funext ν
      have hright : rightPart (embed ν) = fun i => (a i).val := by
        funext i
        simp [rightPart, embed, m, Fin.append_right]
      have hleft : leftPart (embed ν) = ν := by
        funext i
        simp [leftPart, embed, Fin.append_left]
      simp only [rightTail, if_pos hright]
      rw [hleft]
      simp only [embed, layerFastDimension]
      rw [EndpointBasics.additiveFastDegree_append, pow_add]
      ring
    have htail : Summable (fun ν : Fin S.left.count → ℕ =>
        rightMajorant a ν * N.fastRadius ^ additiveFastDegree ν) := by
      simpa [rightMajorant, m, LayerTailRequest.dimension] using
        (N.summable true (.right m) j)
    have hcompSummable : Summable (fun ν => rightTail a (embed ν)) := by
      rw [hcomp]
      exact htail.mul_left (N.fastRadius ^ additiveFastDegree m)
    have hmass : (∑' μ, rightTail a μ) =
        N.fastRadius ^ additiveFastDegree m *
          ∑' ν : Fin S.left.count → ℕ,
            rightMajorant a ν * N.fastRadius ^ additiveFastDegree ν := by
      rw [← Function.Injective.tsum_eq hinj hsupp, hcomp, tsum_mul_left]
    have hmassBound : (∑' μ, rightTail a μ) ≤
        N.fastRadius ^ additiveFastDegree m *
          (N.constant true (.right m) ^ (j + 1) * (j.factorial : ℝ)) := by
      rw [hmass]
      exact mul_le_mul_of_nonneg_left (N.gevrey true (.right m) j)
        (pow_nonneg N.fast_positive.le _)
    exact ⟨(Function.Injective.summable_iff hinj hzero).mp hcompSummable, by
      simpa [m] using hmassBound⟩
  have hleftEnvelope : Summable leftEnvelope := by
    dsimp [leftEnvelope]
    exact summable_sum (s := Finset.univ) fun a _ => (hleftTailData a).1
  have hrightEnvelope : Summable rightEnvelope := by
    dsimp [rightEnvelope]
    exact summable_sum (s := Finset.univ) fun a _ => (hrightTailData a).1
  have hleftTail_nonneg (a : Fin S.left.count → Fin (K + 1)) (μ : LayerFastIndex S) :
      0 ≤ leftTail a μ := by
    simp only [leftTail, leftMajorant]
    split_ifs
    · exact mul_nonneg (N.majorant_nonnegative true _ j _) (pow_nonneg N.fast_positive.le _)
    · exact le_rfl
  have hrightTail_nonneg (a : Fin S.right.count → Fin (K + 1)) (μ : LayerFastIndex S) :
      0 ≤ rightTail a μ := by
    simp only [rightTail, rightMajorant]
    split_ifs
    · exact mul_nonneg (N.majorant_nonnegative true _ j _) (pow_nonneg N.fast_positive.le _)
    · exact le_rfl
  have hleftEnvelope_nonneg (μ : LayerFastIndex S) : 0 ≤ leftEnvelope μ :=
    Finset.sum_nonneg fun a _ => hleftTail_nonneg a μ
  have hrightEnvelope_nonneg (μ : LayerFastIndex S) : 0 ≤ rightEnvelope μ :=
    Finset.sum_nonneg fun a _ => hrightTail_nonneg a μ
  let LConst : ℝ := ∑ a : Fin S.left.count → Fin (K + 1),
    N.fastRadius ^ additiveFastDegree (fun i => (a i).val) *
      (N.constant true (.left (fun i => (a i).val)) ^ (j + 1) * (j.factorial : ℝ))
  let RConst : ℝ := ∑ a : Fin S.right.count → Fin (K + 1),
    N.fastRadius ^ additiveFastDegree (fun i => (a i).val) *
      (N.constant true (.right (fun i => (a i).val)) ^ (j + 1) * (j.factorial : ℝ))
  have hLConst0 : 0 ≤ LConst := by
    dsimp [LConst]
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (pow_nonneg N.fast_positive.le _)
      (mul_nonneg
        (pow_nonneg (N.constant_positive true
          (.left (S := S) (fun i => (a i).val))).le _)
        (Nat.cast_nonneg _))
  have hRConst0 : 0 ≤ RConst := by
    dsimp [RConst]
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (pow_nonneg N.fast_positive.le _)
      (mul_nonneg
        (pow_nonneg (N.constant_positive true
          (.right (S := S) (fun i => (a i).val))).le _)
        (Nat.cast_nonneg _))
  have hleftEnvelopeMass : (∑' μ, leftEnvelope μ) ≤ LConst := by
    have hsum : (∑' μ, leftEnvelope μ) =
        ∑ a : Fin S.left.count → Fin (K + 1), ∑' μ, leftTail a μ := by
      dsimp [leftEnvelope]
      simpa using (Summable.tsum_finsetSum (s := Finset.univ)
        (fun a ha => (hleftTailData a).1))
    rw [hsum]
    dsimp [LConst]
    apply Finset.sum_le_sum
    intro a ha
    exact (hleftTailData a).2
  have hrightEnvelopeMass : (∑' μ, rightEnvelope μ) ≤ RConst := by
    have hsum : (∑' μ, rightEnvelope μ) =
        ∑ a : Fin S.right.count → Fin (K + 1), ∑' μ, rightTail a μ := by
      dsimp [rightEnvelope]
      simpa using (Summable.tsum_finsetSum (s := Finset.univ)
        (fun a ha => (hrightTailData a).1))
    rw [hsum]
    dsimp [RConst]
    apply Finset.sum_le_sum
    intro a ha
    exact (hrightTailData a).2
  refine ⟨LConst + RConst, add_nonneg hLConst0 hRConst0, ?_⟩
  intro x hx c hc0 hcBound
  let target : LayerFastIndex S → ℝ := fun μ =>
    ‖if chargeRetained S K μ then N.transform j μ x else 0‖ *
      N.fastRadius ^ additiveFastDegree μ
  let g : LayerFastIndex S → ℝ := fun μ =>
    if chargeRetained S K μ then ‖N.transform j μ x‖ * c μ else 0
  have htargetBound (μ : LayerFastIndex S) : target μ ≤ leftEnvelope μ + rightEnvelope μ := by
    by_cases hret : chargeRetained S K μ
    · rcases hret with hleft | hright
      · have hcoord : ∀ i, leftPart μ i ≤ K := by
          intro i
          exact EndpointBasics.layerLeftCoordinate_le_of_charge_le hleft i
        let a : Fin S.left.count → Fin (K + 1) :=
          fun i => ⟨leftPart μ i, Nat.lt_succ_of_le (hcoord i)⟩
        have ha : leftPart μ = fun i => (a i).val := by
          funext i
          simp [a]
        have hmajor : ‖N.transform j μ x‖ ≤
            N.majorant true (.left (leftPart μ)) j (rightPart μ) := by
          have h := N.majorizes true (.left (leftPart μ)) j (rightPart μ) x hx
          simpa [LayerTailRequest.index, hsplit μ] using h
        have hterm : leftTail a μ =
            N.majorant true (.left (leftPart μ)) j (rightPart μ) *
              N.fastRadius ^ additiveFastDegree μ := by
          dsimp [leftTail]
          rw [if_pos ha]
        have hsel : leftTail a μ ≤ leftEnvelope μ := by
          dsimp [leftEnvelope]
          exact Finset.single_le_sum (fun b _ => hleftTail_nonneg b μ)
            (Finset.mem_univ a)
        calc
          target μ = ‖N.transform j μ x‖ * N.fastRadius ^ additiveFastDegree μ := by
            simp [target, chargeRetained, hleft]
          _ ≤ leftTail a μ := by
            rw [hterm]
            exact mul_le_mul_of_nonneg_right hmajor
              (pow_nonneg N.fast_positive.le _)
          _ ≤ leftEnvelope μ := hsel
          _ ≤ leftEnvelope μ + rightEnvelope μ :=
            le_add_of_nonneg_right (hrightEnvelope_nonneg μ)
      · have hcoord : ∀ i, rightPart μ i ≤ K := by
          intro i
          exact EndpointBasics.layerRightCoordinate_le_of_charge_le hright i
        let a : Fin S.right.count → Fin (K + 1) :=
          fun i => ⟨rightPart μ i, Nat.lt_succ_of_le (hcoord i)⟩
        have ha : rightPart μ = fun i => (a i).val := by
          funext i
          simp [a]
        have hmajor : ‖N.transform j μ x‖ ≤
            N.majorant true (.right (rightPart μ)) j (leftPart μ) := by
          have h := N.majorizes true (.right (rightPart μ)) j (leftPart μ) x hx
          simpa [LayerTailRequest.index, hsplit μ] using h
        have hterm : rightTail a μ =
            N.majorant true (.right (rightPart μ)) j (leftPart μ) *
              N.fastRadius ^ additiveFastDegree μ := by
          dsimp [rightTail]
          rw [if_pos ha]
        have hsel : rightTail a μ ≤ rightEnvelope μ := by
          dsimp [rightEnvelope]
          exact Finset.single_le_sum (fun b _ => hrightTail_nonneg b μ)
            (Finset.mem_univ a)
        calc
          target μ = ‖N.transform j μ x‖ * N.fastRadius ^ additiveFastDegree μ := by
            simp [target, chargeRetained, hright]
          _ ≤ rightTail a μ := by
            rw [hterm]
            exact mul_le_mul_of_nonneg_right hmajor
              (pow_nonneg N.fast_positive.le _)
          _ ≤ rightEnvelope μ := hsel
          _ ≤ leftEnvelope μ + rightEnvelope μ :=
            le_add_of_nonneg_left (hleftEnvelope_nonneg μ)
    · change ‖if chargeRetained S K μ then N.transform j μ x else 0‖ *
        N.fastRadius ^ additiveFastDegree μ ≤ leftEnvelope μ + rightEnvelope μ
      rw [if_neg hret]
      simp only [norm_zero, zero_mul]
      exact add_nonneg (hleftEnvelope_nonneg μ) (hrightEnvelope_nonneg μ)
  have htarget : Summable target := by
    apply Summable.of_nonneg_of_le
      (fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg N.fast_positive.le _))
      htargetBound
    exact hleftEnvelope.add hrightEnvelope
  have hgPoint (μ : LayerFastIndex S) : g μ ≤ target μ := by
    by_cases hret : chargeRetained S K μ
    · simp [g, target, hret]
      exact mul_le_mul_of_nonneg_left (hcBound μ) (norm_nonneg (N.transform j μ x))
    · simp [g, target, hret]
  have hg : Summable g := by
    apply Summable.of_nonneg_of_le
      (fun μ => by
        by_cases hret : chargeRetained S K μ
        · simp [g, hret]; exact mul_nonneg (norm_nonneg _) (hc0 μ)
        · simp [g, hret])
      hgPoint htarget
  have htargetMass : (∑' μ, target μ) ≤ LConst + RConst := by
    calc
      (∑' μ, target μ) ≤ ∑' μ, (leftEnvelope μ + rightEnvelope μ) :=
        htarget.tsum_le_tsum htargetBound (hleftEnvelope.add hrightEnvelope)
      _ = (∑' μ, leftEnvelope μ) + ∑' μ, rightEnvelope μ :=
        Summable.tsum_add hleftEnvelope hrightEnvelope
      _ ≤ LConst + RConst := add_le_add hleftEnvelopeMass hrightEnvelopeMass
  exact ⟨hg, (hg.tsum_le_tsum hgPoint htarget).trans htargetMass⟩

/- Task sheet. source: `07-regular.tex:334–397` (endpoint arguments `(e, d ζ^b)` and `(e ζ^a, d)`, charge budget), `07-regular.tex:184–303`.
idea: for each slow order, dominate the retained transform coefficients by finite sums of fixed-side tails. A retained index has
left charge or right charge at most `K'`, so positivity of the side weights bounds each coordinate on that side. Apply
`N.majorizes` termwise and use `N.summable` and `N.gevrey` on each opposite-side tail; the amplitude monomial is bounded by
`N.fastRadius ^ additiveFastDegree` on the box for `w`. Retained indices are monotone in the budget, so subtracting the two
transforms leaves only `chargeRetained K' ∧ ¬ chargeRetained K`; `omitted_charge_lower_bounds` gives left charge at least
`K + 1` on this strip. At slow time one,
`fastMonomial (layerEndpointLeft S w ζ) μ = fastMonomial (Fin.append w.1 w.2.1) μ * ζ ^ layerLeftCharge S μ`
(`fastMonomial_layerEndpointLeft`), and `‖ζ‖ ^ leftCharge ≤ ‖ζ‖ ^ (K + 1)` for `‖ζ‖ ≤ 1`. Sum over `j < J` using
`‖h‖ ≤ 1`; each `C_j` is the finite sum of the fixed-side Gevrey bounds. -/
/-- The left-endpoint analogue of `chargeTransform_strip_right`, with the left charges. -/
theorem chargeTransform_strip_left {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N) {K K' : ℕ} (hK : K ≤ K')
    (J : ℕ) (w : LayerBoundedPoint S)
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : OneRatePoint S.ordinaryDimension) (ζ h : ℂ),
      x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) →
      ‖ζ‖ ≤ 1 → ‖h‖ ≤ 1 →
      ‖chargeTransform N K' J x (layerEndpointLeft S w ζ) h -
        chargeTransform N K J x (layerEndpointLeft S w ζ) h‖ ≤ C * ‖ζ‖ ^ (K + 1) := by
  classical
  let Cj : ℕ → ℝ := fun j => Classical.choose (retained_transform_majorant_bound N K' j)
  have hCj0 (j : ℕ) : 0 ≤ Cj j :=
    (Classical.choose_spec (retained_transform_majorant_bound N K' j)).1
  have hCj (j : ℕ) :
      ∀ x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius),
      ∀ c : LayerFastIndex S → ℝ, (∀ μ, 0 ≤ c μ) →
        (∀ μ, c μ ≤ N.fastRadius ^ additiveFastDegree μ) →
        Summable (fun μ : LayerFastIndex S => if chargeRetained S K' μ then
          ‖N.transform j μ x‖ * c μ else 0) ∧
        (∑' μ : LayerFastIndex S, if chargeRetained S K' μ then
          ‖N.transform j μ x‖ * c μ else 0) ≤ Cj j :=
    (Classical.choose_spec (retained_transform_majorant_bound N K' j)).2
  let C : ℝ := ∑ j ∈ Finset.range J, Cj j
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    exact Finset.sum_nonneg fun j hj => hCj0 j
  · intro x ζ h hx hζ hh
    let b : LayerFastIndex S → ℝ := fun μ =>
      ‖fastMonomial (Fin.append w.1 w.2.1) μ‖
    let G : ℕ → LayerFastIndex S → ℝ := fun j μ =>
      if chargeRetained S K' μ then ‖N.transform j μ x‖ * b μ else 0
    let F' : ℕ → LayerFastIndex S → ℂ := fun j μ =>
      if chargeRetained S K' μ then
        N.transform j μ x * fastMonomial (layerEndpointLeft S w ζ) μ else 0
    let F : ℕ → LayerFastIndex S → ℂ := fun j μ =>
      if chargeRetained S K μ then
        N.transform j μ x * fastMonomial (layerEndpointLeft S w ζ) μ else 0
    let D : ℕ → LayerFastIndex S → ℂ := fun j μ => F' j μ - F j μ
    let P : ℝ := ‖ζ‖ ^ (K + 1)
    have hP0 : 0 ≤ P := by positivity
    have hb0 (μ : LayerFastIndex S) : 0 ≤ b μ := by
      simp [b]
    have hbBound (μ : LayerFastIndex S) :
        b μ ≤ N.fastRadius ^ additiveFastDegree μ := by
      exact EndpointBasics.norm_layerAmplitude_fastMonomial_le_radius B hw μ
    have htail (j : ℕ) : Summable (G j) ∧ (∑' μ, G j μ) ≤ Cj j := by
      simpa [G, b] using hCj j x hx b hb0 hbBound
    have hretainedMono (μ : LayerFastIndex S) (hm : chargeRetained S K μ) :
        chargeRetained S K' μ := by
      rcases hm with hm | hm
      · exact Or.inl (hm.trans hK)
      · exact Or.inr (hm.trans hK)
    have hfactor (μ : LayerFastIndex S) :
        fastMonomial (layerEndpointLeft S w ζ) μ =
          fastMonomial (Fin.append w.1 w.2.1) μ * ζ ^ layerLeftCharge S μ := by
      simpa [layerFastDimension] using
        (fastMonomial_layerEndpointLeft (S := S) w ζ μ)
    have hendpointBound (μ : LayerFastIndex S) :
        ‖fastMonomial (layerEndpointLeft S w ζ) μ‖ ≤ b μ := by
      calc
        ‖fastMonomial (layerEndpointLeft S w ζ) μ‖ =
            b μ * ‖ζ‖ ^ layerLeftCharge S μ := by
          rw [hfactor μ, norm_mul, norm_pow]
        _ ≤ b μ * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg ζ) hζ) (hb0 μ)
        _ = b μ := by ring
    have hendpointStrip (μ : LayerFastIndex S) (hmiss : ¬ chargeRetained S K μ) :
        ‖fastMonomial (layerEndpointLeft S w ζ) μ‖ ≤ b μ * P := by
      have hcharge := (omitted_charge_lower_bounds hmiss).1
      have hpow : ‖ζ‖ ^ layerLeftCharge S μ ≤ P := by
        dsimp [P]
        exact pow_le_pow_of_le_one (norm_nonneg ζ) hζ hcharge
      calc
        ‖fastMonomial (layerEndpointLeft S w ζ) μ‖ =
            b μ * ‖ζ‖ ^ layerLeftCharge S μ := by
          rw [hfactor μ, norm_mul, norm_pow]
        _ ≤ b μ * P := mul_le_mul_of_nonneg_left hpow (hb0 μ)
    have hF' (j : ℕ) : Summable (F' j) := by
      apply Summable.of_norm_bounded (htail j).1
      intro μ
      by_cases hm : chargeRetained S K' μ
      · simpa [F', G, hm, norm_mul] using
          (mul_le_mul_of_nonneg_left (hendpointBound μ)
            (norm_nonneg (N.transform j μ x)))
      · simp [F', G, hm]
    have hF (j : ℕ) : Summable (F j) := by
      apply Summable.of_norm_bounded (htail j).1
      intro μ
      by_cases hm : chargeRetained S K μ
      · have hm' := hretainedMono μ hm
        simpa [F, G, hm, hm', norm_mul] using
          (mul_le_mul_of_nonneg_left (hendpointBound μ)
            (norm_nonneg (N.transform j μ x)))
      · simp only [F, if_neg hm, norm_zero]
        by_cases hm' : chargeRetained S K' μ
        · simp only [G, if_pos hm']
          positivity
        · simp [G, hm']
    have hDpoint (j : ℕ) (μ : LayerFastIndex S) :
        ‖D j μ‖ ≤ P * G j μ := by
      by_cases hm : chargeRetained S K μ
      · have hm' := hretainedMono μ hm
        simp [D, F', F, G, hm, hm']
        positivity
      · by_cases hm' : chargeRetained S K' μ
        · have hmon := hendpointStrip μ hm
          simp only [D, F', F, if_pos hm', if_neg hm, sub_zero]
          calc
            ‖N.transform j μ x * fastMonomial (layerEndpointLeft S w ζ) μ‖ =
                ‖N.transform j μ x‖ * ‖fastMonomial (layerEndpointLeft S w ζ) μ‖ := norm_mul _ _
            _ ≤ ‖N.transform j μ x‖ * (b μ * P) :=
                  mul_le_mul_of_nonneg_left hmon (norm_nonneg _)
            _ = P * (‖N.transform j μ x‖ * b μ) := by ring
            _ = P * G j μ := by simp [G, hm']
        · simp [D, F', F, G, hm, hm']
    have hD (j : ℕ) : Summable (D j) :=
      Summable.of_norm_bounded ((htail j).1.mul_left P) (hDpoint j)
    have hinnerEq (j : ℕ) :
        (∑' μ, F' j μ) - (∑' μ, F j μ) = ∑' μ, D j μ := by
      calc
        (∑' μ, F' j μ) - (∑' μ, F j μ) = ∑' μ, (F' j μ - F j μ) :=
          ((hF' j).tsum_sub (hF j)).symm
        _ = ∑' μ, D j μ := by rfl
    have hinnerBound (j : ℕ) : ‖∑' μ, D j μ‖ ≤ P * Cj j := by
      have hsumNorm := (hD j).norm.tsum_le_tsum (hDpoint j) ((htail j).1.mul_left P)
      rw [tsum_mul_left] at hsumNorm
      calc
        ‖∑' μ, D j μ‖ ≤ ∑' μ, ‖D j μ‖ := norm_tsum_le_tsum_norm (hD j).norm
        _ ≤ P * ∑' μ, G j μ := hsumNorm
        _ ≤ P * Cj j := mul_le_mul_of_nonneg_left (htail j).2 hP0
    have htransform :
        chargeTransform N K' J x (layerEndpointLeft S w ζ) h -
            chargeTransform N K J x (layerEndpointLeft S w ζ) h =
          ∑ j ∈ Finset.range J, h ^ j * (∑' μ, D j μ) := by
      unfold chargeTransform
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      change h ^ j * (∑' μ, F' j μ) - h ^ j * (∑' μ, F j μ) =
        h ^ j * (∑' μ, D j μ)
      calc
        h ^ j * (∑' μ, F' j μ) - h ^ j * (∑' μ, F j μ) =
            h ^ j * ((∑' μ, F' j μ) - ∑' μ, F j μ) := by rw [mul_sub]
        _ = h ^ j * (∑' μ, D j μ) := by rw [hinnerEq j]
    have hpowh (j : ℕ) : ‖h‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg h) hh
    rw [htransform]
    calc
      ‖∑ j ∈ Finset.range J, h ^ j * (∑' μ, D j μ)‖ ≤
          ∑ j ∈ Finset.range J, ‖h ^ j * (∑' μ, D j μ)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J, P * Cj j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, norm_pow]
        calc
          ‖h‖ ^ j * ‖∑' μ, D j μ‖ ≤ 1 * ‖∑' μ, D j μ‖ :=
            mul_le_mul_of_nonneg_right (hpowh j) (norm_nonneg _)
          _ ≤ 1 * (P * Cj j) :=
            mul_le_mul_of_nonneg_left (hinnerBound j) (by norm_num)
          _ = P * Cj j := one_mul _
      _ = P * C := by
        dsimp [C]
        rw [Finset.mul_sum]
      _ = C * ‖ζ‖ ^ (K + 1) := by dsimp [P]; ring

end Hilbert16.OneRateLayers
