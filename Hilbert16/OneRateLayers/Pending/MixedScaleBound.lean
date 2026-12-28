import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.CoefficientBasics
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.RetainedSummable
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The mixed retained monomials are of positive charge on weighted polydiscs
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem layerLeftCharge_pos_of_not_left_pure {S : LayerSpec}
    (μ : LayerFastIndex S) (hμ : ¬ ∀ i, μ (Fin.castAdd S.right.count i) = 0) :
    0 < layerLeftCharge S μ := by
  unfold layerLeftCharge
  apply Finset.sum_pos'
  · intro i hi
    exact Nat.zero_le _
  · obtain ⟨i, hi⟩ := not_forall.mp hμ
    exact ⟨i, Finset.mem_univ i,
      Nat.mul_pos (S.left.positive i) (Nat.pos_of_ne_zero hi)⟩

private theorem layerRightCharge_pos_of_not_right_pure {S : LayerSpec}
    (μ : LayerFastIndex S) (hμ : ¬ ∀ i, μ (Fin.natAdd S.left.count i) = 0) :
    0 < layerRightCharge S μ := by
  unfold layerRightCharge
  apply Finset.sum_pos'
  · intro i hi
    exact Nat.zero_le _
  · obtain ⟨i, hi⟩ := not_forall.mp hμ
    exact ⟨i, Finset.mem_univ i,
      Nat.mul_pos (S.right.positive i) (Nat.pos_of_ne_zero hi)⟩

private def layerLeftVectorCharge (S : LayerSpec) (a : Fin S.left.count → ℕ) : ℕ :=
  ∑ i, S.left.weight i * a i

private def layerRightVectorCharge (S : LayerSpec) (b : Fin S.right.count → ℕ) : ℕ :=
  ∑ i, S.right.weight i * b i

private theorem layerLeftCharge_append {S : LayerSpec}
    (a : Fin S.left.count → ℕ) (b : Fin S.right.count → ℕ) :
    layerLeftCharge S (Fin.append a b) = layerLeftVectorCharge S a := by
  simp [layerLeftCharge, layerLeftVectorCharge, Fin.append_left]

private theorem layerRightCharge_append {S : LayerSpec}
    (a : Fin S.left.count → ℕ) (b : Fin S.right.count → ℕ) :
    layerRightCharge S (Fin.append a b) = layerRightVectorCharge S b := by
  simp [layerRightCharge, layerRightVectorCharge, Fin.append_right]

private theorem additiveFastDegree_append {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) :
    additiveFastDegree (Fin.append a b) = additiveFastDegree a + additiveFastDegree b := by
  unfold additiveFastDegree
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

private def layerFastIndexEquiv (S : LayerSpec) :
    LayerFastIndex S ≃ (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) where
  toFun μ := (fun i => μ (Fin.castAdd S.right.count i),
    fun i => μ (Fin.natAdd S.left.count i))
  invFun p := Fin.append p.1 p.2
  left_inv μ := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · funext i
      simp [Fin.append_left]
    · funext i
      simp [Fin.append_right]

private theorem layerLeftVectorCoordinate_le {S : LayerSpec} {K : ℕ}
    {a : Fin S.left.count → ℕ} (ha : layerLeftVectorCharge S a ≤ K) (i : Fin S.left.count) :
    a i ≤ K := by
  have hterm : S.left.weight i * a i ≤ layerLeftVectorCharge S a := by
    unfold layerLeftVectorCharge
    exact Finset.single_le_sum (f := fun k => S.left.weight k * a k)
      (fun k hk => Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.le_mul_of_pos_left _ (S.left.positive i)).trans (hterm.trans ha)

private theorem layerRightVectorCoordinate_le {S : LayerSpec} {K : ℕ}
    {b : Fin S.right.count → ℕ} (hb : layerRightVectorCharge S b ≤ K) (i : Fin S.right.count) :
    b i ≤ K := by
  have hterm : S.right.weight i * b i ≤ layerRightVectorCharge S b := by
    unfold layerRightVectorCharge
    exact Finset.single_le_sum (f := fun k => S.right.weight k * b k)
      (fun k hk => Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.le_mul_of_pos_left _ (S.right.positive i)).trans (hterm.trans hb)

private theorem finite_leftVectorCharge_le (S : LayerSpec) (K : ℕ) :
    {a : Fin S.left.count → ℕ | layerLeftVectorCharge S a ≤ K}.Finite := by
  classical
  let encode : (Fin S.left.count → Fin (K + 1)) → (Fin S.left.count → ℕ) :=
    fun a i => (a i).val
  apply (Set.finite_range encode).subset
  intro a ha
  let b : Fin S.left.count → Fin (K + 1) :=
    fun i => ⟨a i, by have hi := layerLeftVectorCoordinate_le ha i; omega⟩
  refine ⟨b, ?_⟩
  funext i
  rfl

private theorem finite_rightVectorCharge_le (S : LayerSpec) (K : ℕ) :
    {b : Fin S.right.count → ℕ | layerRightVectorCharge S b ≤ K}.Finite := by
  classical
  let encode : (Fin S.right.count → Fin (K + 1)) → (Fin S.right.count → ℕ) :=
    fun b i => (b i).val
  apply (Set.finite_range encode).subset
  intro b hb
  let c : Fin S.right.count → Fin (K + 1) :=
    fun i => ⟨b i, by have hi := layerRightVectorCoordinate_le hb i; omega⟩
  refine ⟨c, ?_⟩
  funext i
  rfl

private theorem summable_retained_transform_coefficients {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
      (4 * N.stateRadius) (4 * N.parameterRadius)) :
    Summable (fun μ : LayerFastIndex S => ‖if chargeRetained S K μ then
      N.transform j μ x else 0‖ * N.fastRadius ^ additiveFastDegree μ) := by
  classical
  let e := layerFastIndexEquiv S
  let leftMajorant : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ :=
    fun p => if layerLeftVectorCharge S p.1 ≤ K then
      N.majorant true (.left p.1) j p.2 *
        N.fastRadius ^ additiveFastDegree (Fin.append p.1 p.2) else 0
  let rightMajorant : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) → ℝ :=
    fun p => if layerRightVectorCharge S p.1 ≤ K then
      N.majorant true (.right p.1) j p.2 *
        N.fastRadius ^ additiveFastDegree (Fin.append p.2 p.1) else 0
  have hleftNonneg (p) : 0 ≤ leftMajorant p := by
    by_cases h : layerLeftVectorCharge S p.1 ≤ K
    · simp [leftMajorant, h]
      exact mul_nonneg (N.majorant_nonnegative true (.left p.1) j p.2)
        (pow_nonneg N.fast_positive.le _)
    · simp [leftMajorant, h]
  have hrightNonneg (p) : 0 ≤ rightMajorant p := by
    by_cases h : layerRightVectorCharge S p.1 ≤ K
    · simp [rightMajorant, h]
      exact mul_nonneg (N.majorant_nonnegative true (.right p.1) j p.2)
        (pow_nonneg N.fast_positive.le _)
    · simp [rightMajorant, h]
  have hleftPair : Summable leftMajorant := by
    refine (summable_prod_of_nonneg hleftNonneg).2 ?_
    constructor
    · intro a
      by_cases ha : layerLeftVectorCharge S a ≤ K
      · simpa [leftMajorant, ha, additiveFastDegree_append, pow_add, mul_assoc,
          mul_comm, mul_left_comm, LayerTailRequest.dimension] using
          (N.summable true (.left a) j).mul_left
            (N.fastRadius ^ additiveFastDegree a)
      · simp [leftMajorant, ha]
    · have houter : Summable (fun a : Fin S.left.count → ℕ => ∑' b, leftMajorant (a, b)) := by
        apply summable_of_hasFiniteSupport
        apply (finite_leftVectorCharge_le S K).subset
        intro a ha
        by_contra hcharge
        have hnot : ¬ layerLeftVectorCharge S a ≤ K := by simpa using hcharge
        have hz : (∑' b, leftMajorant (a, b)) = 0 := by
          simp [leftMajorant, hnot]
        simpa [Function.support, hz] using ha
      exact houter
  have hrightPair : Summable rightMajorant := by
    refine (summable_prod_of_nonneg hrightNonneg).2 ?_
    constructor
    · intro b
      by_cases hb : layerRightVectorCharge S b ≤ K
      · simpa [rightMajorant, hb, additiveFastDegree_append, pow_add, mul_assoc,
          mul_comm, mul_left_comm, LayerTailRequest.dimension] using
          (N.summable true (.right b) j).mul_left
            (N.fastRadius ^ additiveFastDegree b)
      · simp [rightMajorant, hb]
    · have houter : Summable (fun b : Fin S.right.count → ℕ => ∑' a, rightMajorant (b, a)) := by
        apply summable_of_hasFiniteSupport
        apply (finite_rightVectorCharge_le S K).subset
        intro b hb
        by_contra hcharge
        have hnot : ¬ layerRightVectorCharge S b ≤ K := by simpa using hcharge
        have hz : (∑' a, rightMajorant (b, a)) = 0 := by
          simp [rightMajorant, hnot]
        simpa [Function.support, hz] using hb
      exact houter
  let leftBound (μ : LayerFastIndex S) : ℝ := leftMajorant (e μ)
  let rightBound (μ : LayerFastIndex S) : ℝ := rightMajorant ((e μ).2, (e μ).1)
  have hleftSummable : Summable leftBound := by
    exact hleftPair.comp_injective e.injective
  have hrightSummable : Summable rightBound := by
    apply hrightPair.comp_injective
    intro μ ν h
    apply e.injective
    exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
  have hdecomp (μ : LayerFastIndex S) : Fin.append (e μ).1 (e μ).2 = μ := by
    exact e.left_inv μ
  have hleftCharge (μ : LayerFastIndex S) :
      layerLeftVectorCharge S (e μ).1 = layerLeftCharge S μ := by
    calc
      layerLeftVectorCharge S (e μ).1 = layerLeftCharge S (Fin.append (e μ).1 (e μ).2) :=
        (layerLeftCharge_append (e μ).1 (e μ).2).symm
      _ = layerLeftCharge S μ := by rw [hdecomp μ]
  have hrightCharge (μ : LayerFastIndex S) :
      layerRightVectorCharge S (e μ).2 = layerRightCharge S μ := by
    calc
      layerRightVectorCharge S (e μ).2 = layerRightCharge S (Fin.append (e μ).1 (e μ).2) :=
        (layerRightCharge_append (e μ).1 (e μ).2).symm
      _ = layerRightCharge S μ := by rw [hdecomp μ]
  have hbound (μ : LayerFastIndex S) :
      ‖if chargeRetained S K μ then N.transform j μ x else 0‖ *
        N.fastRadius ^ additiveFastDegree μ ≤ leftBound μ + rightBound μ := by
    by_cases hret : chargeRetained S K μ
    · rcases hret with hleft | hright
      · have hleftSmall : layerLeftVectorCharge S (e μ).1 ≤ K := by
          rw [hleftCharge μ]
          exact hleft
        have hret' : chargeRetained S K μ := Or.inl hleft
        have hmaj : ‖N.transform j μ x‖ ≤ N.majorant true (.left (e μ).1) j (e μ).2 := by
          have h := N.majorizes true (.left (e μ).1) j (e μ).2 x hx
          simpa [LayerTailRequest.index, hdecomp μ] using h
        have hleftForm : leftBound μ =
            N.majorant true (.left (e μ).1) j (e μ).2 *
              N.fastRadius ^ additiveFastDegree μ := by
          simp only [leftBound, leftMajorant, if_pos hleftSmall]
          rw [hdecomp μ]
          rfl
        calc
          ‖if chargeRetained S K μ then N.transform j μ x else 0‖ *
              N.fastRadius ^ additiveFastDegree μ =
              ‖N.transform j μ x‖ * N.fastRadius ^ additiveFastDegree μ := by simp [hret']
          _ ≤ leftBound μ := by
              rw [hleftForm]
              exact mul_le_mul_of_nonneg_right hmaj (pow_nonneg N.fast_positive.le _)
          _ ≤ leftBound μ + rightBound μ := le_add_of_nonneg_right
              (hrightNonneg ((e μ).2, (e μ).1))
      · have hrightSmall : layerRightVectorCharge S (e μ).2 ≤ K := by
          rw [hrightCharge μ]
          exact hright
        have hret' : chargeRetained S K μ := Or.inr hright
        have hmaj : ‖N.transform j μ x‖ ≤ N.majorant true (.right (e μ).2) j (e μ).1 := by
          have h := N.majorizes true (.right (e μ).2) j (e μ).1 x hx
          simpa [LayerTailRequest.index, hdecomp μ] using h
        have hrightForm : rightBound μ =
            N.majorant true (.right (e μ).2) j (e μ).1 *
              N.fastRadius ^ additiveFastDegree μ := by
          simp only [rightBound, rightMajorant, if_pos hrightSmall]
          rw [hdecomp μ]
          rfl
        calc
          ‖if chargeRetained S K μ then N.transform j μ x else 0‖ *
              N.fastRadius ^ additiveFastDegree μ =
              ‖N.transform j μ x‖ * N.fastRadius ^ additiveFastDegree μ := by simp [hret']
          _ ≤ rightBound μ := by
              rw [hrightForm]
              exact mul_le_mul_of_nonneg_right hmaj (pow_nonneg N.fast_positive.le _)
          _ ≤ leftBound μ + rightBound μ := le_add_of_nonneg_left
              (hleftNonneg (e μ))
    · simp [hret]
      exact add_nonneg (hleftNonneg (e μ)) (hrightNonneg ((e μ).2, (e μ).1))
  exact Summable.of_nonneg_of_le
    (fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg N.fast_positive.le _))
    hbound (hleftSummable.add hrightSummable)

private theorem mixed_fastMonomial_norm_le {S : LayerSpec} (left : Bool)
    {ε r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hr0 : 0 ≤ r)
    (y : ComplexSpace (layerFastDimension S + 1))
    (hy : ∀ i, ‖y i‖ ≤ ε ^ layerSideWeight S left i * r)
    (μ : LayerFastIndex S) (hμ : ¬ chargePure S μ) :
    ‖fastMonomial (fun i => y (Fin.castAdd 1 i)) μ‖ ≤
      ε * r ^ additiveFastDegree μ := by
  have hparts : (¬ ∀ i, μ (Fin.castAdd S.right.count i) = 0) ∧
      ¬ ∀ i, μ (Fin.natAdd S.left.count i) = 0 := by
    simpa [chargePure] using hμ
  have hleft : 0 < layerLeftCharge S μ :=
    layerLeftCharge_pos_of_not_left_pure μ hparts.1
  have hright : 0 < layerRightCharge S μ :=
    layerRightCharge_pos_of_not_right_pure μ hparts.2
  have hcharge : 1 ≤ (if left then layerLeftCharge S μ else layerRightCharge S μ) := by
    cases left with
    | true => exact Nat.succ_le_of_lt hleft
    | false => exact Nat.succ_le_of_lt hright
  let W : Fin (layerFastDimension S) → ℕ :=
    fun i => layerSideWeight S left (Fin.castAdd 1 i)
  have hweightSum : (∑ i, W i * μ i) =
      (if left then layerLeftCharge S μ else layerRightCharge S μ) := by
    cases left with
    | true =>
        have h := sum_layerSideWeight_true S 0 μ
        rw [Fin.sum_univ_add] at h
        simpa [W, layerFormalIndex, layerSideWeight] using h
    | false =>
        have h := sum_layerSideWeight_false S 0 μ
        rw [Fin.sum_univ_add] at h
        simpa [W, layerFormalIndex, layerSideWeight] using h
  have hcoord (i : Fin (layerFastDimension S)) :
      ‖y (Fin.castAdd 1 i)‖ ≤ ε ^ W i * r := by
    simpa [W] using hy (Fin.castAdd 1 i)
  have hprod_form :
      (∏ i : Fin (layerFastDimension S),
        (ε ^ W i * r) ^ μ i) =
        ε ^ (∑ i : Fin (layerFastDimension S), W i * μ i) *
          r ^ additiveFastDegree μ := by
    calc
      (∏ i : Fin (layerFastDimension S), (ε ^ W i * r) ^ μ i) =
          ∏ i, (ε ^ (W i * μ i) * r ^ μ i) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [mul_pow, ← pow_mul]
      _ = (∏ i, ε ^ (W i * μ i)) * (∏ i, r ^ μ i) := Finset.prod_mul_distrib
      _ = ε ^ (∑ i, W i * μ i) * r ^ additiveFastDegree μ := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
          additiveFastDegree]
  have hmon : ‖fastMonomial (fun i => y (Fin.castAdd 1 i)) μ‖ =
      ∏ i : Fin (layerFastDimension S), ‖y (Fin.castAdd 1 i)‖ ^ μ i := by
    simp [fastMonomial, norm_prod, norm_pow]
  have hcoord_prod :
      (∏ i : Fin (layerFastDimension S), ‖y (Fin.castAdd 1 i)‖ ^ μ i) ≤
        ∏ i, (ε ^ W i * r) ^ μ i := by
    apply Finset.prod_le_prod₀
    · intro i hi
      exact pow_nonneg (norm_nonneg _) _
    · intro i hi
      exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
  have hεcharge :
      ε ^ (if left then layerLeftCharge S μ else layerRightCharge S μ) ≤ ε := by
    let q := if left then layerLeftCharge S μ else layerRightCharge S μ
    change ε ^ q ≤ ε
    have hq : 1 ≤ q := hcharge
    have hpow : ∀ n : ℕ, ε ^ n ≤ 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ]
          calc
            ε ^ n * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right ih hε0.le
            _ = ε := one_mul _
            _ ≤ 1 := hε1
    rw [show q = (q - 1) + 1 by omega, pow_succ]
    calc
      ε ^ (q - 1) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (hpow _) hε0.le
      _ = ε := one_mul _
  rw [hmon]
  calc
    (∏ i : Fin (layerFastDimension S), ‖y (Fin.castAdd 1 i)‖ ^ μ i) ≤
        ε ^ (∑ i : Fin (layerFastDimension S), W i * μ i) *
          r ^ additiveFastDegree μ := hcoord_prod.trans_eq hprod_form
    _ = ε ^ (if left then layerLeftCharge S μ else layerRightCharge S μ) *
        r ^ additiveFastDegree μ := by rw [hweightSum]
    _ ≤ ε * r ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_right hεcharge (pow_nonneg hr0 _)

/- Proof sketch. Let `r = N.fastRadius / 2`, `E = y ∘ castAdd 1`, and `h = y last`. A mixed index has positive charge on each side. The weighted polydisc bound factors out `ε` from either side's charge; the last coordinate is bounded by `r`. The retained transform coefficients are summable by splitting the retained set into the finitely many bounded left and right profiles and applying the fixed-side normalization majorants. Sum the resulting termwise bounds over the finite slow-order range. -/
/-- On the weighted polydiscs of radii `ε ^ w i` times half the fast radius, for either side weight, the mixed retained monomials of the reduced transform are of order `ε`. -/
theorem chargeMixedTransform_side_bound {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
      (4 * N.stateRadius) (4 * N.parameterRadius)) (left : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ y : ComplexSpace (layerFastDimension S + 1),
        (∀ i, ‖y i‖ ≤ ε ^ layerSideWeight S left i * (N.fastRadius / 2)) →
        ‖chargeMixedTransform N K J x (fun i => y (Fin.castAdd 1 i)) (y (Fin.last _))‖ ≤ C * ε := by
  let r : ℝ := N.fastRadius / 2
  let coeff (j : ℕ) (μ : LayerFastIndex S) : ℝ :=
    ‖if chargeRetained S K μ then N.transform j μ x else 0‖ *
      N.fastRadius ^ additiveFastDegree μ
  let G (j : ℕ) : ℝ := ∑' μ : LayerFastIndex S, coeff j μ
  let C : ℝ := ∑ j ∈ Finset.range J, r ^ j * G j
  have hr0 : 0 < r := by dsimp [r]; linarith [N.fast_positive]
  have hrr : r ≤ N.fastRadius := by dsimp [r]; linarith [N.fast_positive]
  have hC0 : 0 ≤ C := by
    dsimp [C, G, coeff]
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (pow_nonneg hr0.le _)
    apply tsum_nonneg
    intro μ
    exact mul_nonneg (norm_nonneg _) (pow_nonneg N.fast_positive.le _)
  refine ⟨C, hC0, ?_⟩
  intro ε hε hε1 y hy
  have hwlast : layerSideWeight S left (Fin.last _) = 0 := by
    rw [show Fin.last (layerFastDimension S) =
      Fin.natAdd (layerFastDimension S) (0 : Fin 1) by ext; simp]
    simp [layerSideWeight, Fin.append_right]
  have hlast : ‖y (Fin.last _)‖ ≤ r := by
    have h := hy (Fin.last _)
    simpa [r, hwlast] using h
  have hmon (μ : LayerFastIndex S) (hm : ¬ chargePure S μ) :
      ‖fastMonomial (fun i => y (Fin.castAdd 1 i)) μ‖ ≤
        ε * r ^ additiveFastDegree μ :=
    mixed_fastMonomial_norm_le left hε hε1 hr0.le y hy μ hm
  have hret j : Summable (coeff j) := by
    dsimp [coeff]
    exact summable_retained_transform_coefficients N K j hx
  have hinner_bound j :
      ‖∑' μ : LayerFastIndex S,
        if chargeRetained S K μ ∧ ¬ chargePure S μ then
          N.transform j μ x * fastMonomial (fun i => y (Fin.castAdd 1 i)) μ else 0‖ ≤
        ε * G j := by
    let f : LayerFastIndex S → ℂ := fun μ =>
      if chargeRetained S K μ ∧ ¬ chargePure S μ then
        N.transform j μ x * fastMonomial (fun i => y (Fin.castAdd 1 i)) μ else 0
    have hnorm (μ : LayerFastIndex S) : ‖f μ‖ ≤ ε * coeff j μ := by
      dsimp [f, coeff]
      by_cases hm : chargeRetained S K μ ∧ ¬ chargePure S μ
      · have hretμ : chargeRetained S K μ := hm.1
        simp only [if_pos hm, if_pos hretμ, norm_mul]
        calc
          ‖N.transform j μ x‖ * ‖fastMonomial (fun i => y (Fin.castAdd 1 i)) μ‖ ≤
              ‖N.transform j μ x‖ * (ε * r ^ additiveFastDegree μ) :=
                mul_le_mul_of_nonneg_left (hmon μ hm.2) (norm_nonneg _)
          _ = ε * (‖N.transform j μ x‖ * r ^ additiveFastDegree μ) := by ring
          _ ≤ ε * (‖N.transform j μ x‖ * N.fastRadius ^ additiveFastDegree μ) := by
                apply mul_le_mul_of_nonneg_left _ hε.le
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hr0.le hrr _) (norm_nonneg _)
      · simp only [if_neg hm, norm_zero]
        exact mul_nonneg hε.le
          (mul_nonneg (norm_nonneg _) (pow_nonneg N.fast_positive.le _))
    have hsumf : Summable f := by
      apply Summable.of_norm_bounded ((hret j).mul_left ε)
      exact hnorm
    have hsumNorm : Summable (fun μ => ‖f μ‖) := hsumf.norm
    calc
      ‖∑' μ, f μ‖ ≤ ∑' μ, ‖f μ‖ := norm_tsum_le_tsum_norm hsumNorm
      _ ≤ ∑' μ, ε * coeff j μ :=
        hsumNorm.tsum_le_tsum (fun μ => hnorm μ) ((hret j).mul_left ε)
      _ = ε * G j := by simp [G, tsum_mul_left]
  have hinner_nonneg j : 0 ≤ G j := by
    dsimp [G]
    apply tsum_nonneg
    intro μ
    dsimp [coeff]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg N.fast_positive.le _)
  unfold chargeMixedTransform
  calc
    ‖∑ j ∈ Finset.range J, (y (Fin.last _)) ^ j *
        ∑' μ : LayerFastIndex S,
          if chargeRetained S K μ ∧ ¬ chargePure S μ then
            N.transform j μ x * fastMonomial (fun i => y (Fin.castAdd 1 i)) μ else 0‖ ≤
      ∑ j ∈ Finset.range J, ‖(y (Fin.last _)) ^ j *
        ∑' μ : LayerFastIndex S,
          if chargeRetained S K μ ∧ ¬ chargePure S μ then
            N.transform j μ x * fastMonomial (fun i => y (Fin.castAdd 1 i)) μ else 0‖ :=
        norm_sum_le _ _
    _ ≤
      ∑ j ∈ Finset.range J, r ^ j * (ε * G j) := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          ‖(y (Fin.last _)) ^ j *
              ∑' μ : LayerFastIndex S,
                if chargeRetained S K μ ∧ ¬ chargePure S μ then
                  N.transform j μ x * fastMonomial (fun i => y (Fin.castAdd 1 i)) μ else 0‖ ≤
              ‖(y (Fin.last _)) ^ j‖ * (ε * G j) := by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (hinner_bound j) (norm_nonneg _)
          _ ≤ r ^ j * (ε * G j) := by
                apply mul_le_mul_of_nonneg_right
                · rw [norm_pow]
                  exact pow_le_pow_left₀ (norm_nonneg _) hlast _
                · exact mul_nonneg hε.le (hinner_nonneg j)
    _ = ε * C := by
      dsimp [C]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = C * ε := by ring

end Hilbert16.OneRateLayers
