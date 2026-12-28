import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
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
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Pure and mixed parts of the reduced transform
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def leftFixedCharge {S : LayerSpec} (m : Fin S.left.count → ℕ) : ℕ :=
  ∑ i, S.left.weight i * m i

private def rightFixedCharge {S : LayerSpec} (n : Fin S.right.count → ℕ) : ℕ :=
  ∑ i, S.right.weight i * n i

private lemma leftFixedCharge_coord_le {S : LayerSpec} {K : ℕ}
    (m : Fin S.left.count → ℕ) (hm : leftFixedCharge m ≤ K) (i : Fin S.left.count) :
    m i ≤ K := by
  have hw : 1 ≤ S.left.weight i := Nat.succ_le_of_lt (S.left.positive i)
  calc
    m i = 1 * m i := by simp
    _ ≤ S.left.weight i * m i := Nat.mul_le_mul_right _ hw
    _ ≤ leftFixedCharge m := by
      simpa [leftFixedCharge] using
        (Finset.single_le_sum (s := Finset.univ)
          (f := fun k => S.left.weight k * m k)
          (fun k hk => Nat.zero_le _) (Finset.mem_univ i))
    _ ≤ K := hm

private lemma rightFixedCharge_coord_le {S : LayerSpec} {K : ℕ}
    (n : Fin S.right.count → ℕ) (hn : rightFixedCharge n ≤ K) (i : Fin S.right.count) :
    n i ≤ K := by
  have hw : 1 ≤ S.right.weight i := Nat.succ_le_of_lt (S.right.positive i)
  calc
    n i = 1 * n i := by simp
    _ ≤ S.right.weight i * n i := Nat.mul_le_mul_right _ hw
    _ ≤ rightFixedCharge n := by
      simpa [rightFixedCharge] using
        (Finset.single_le_sum (s := Finset.univ)
          (f := fun k => S.right.weight k * n k)
          (fun k hk => Nat.zero_le _) (Finset.mem_univ i))
    _ ≤ K := hn

private def leftTransformEnvelope {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) : ℝ :=
  if leftFixedCharge m ≤ K then
    N.majorant true (.left m) j n * N.fastRadius ^ additiveFastDegree m *
      N.fastRadius ^ additiveFastDegree n
  else 0

private def rightTransformEnvelope {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ)
    (n : Fin S.right.count → ℕ) (m : Fin S.left.count → ℕ) : ℝ :=
  if rightFixedCharge n ≤ K then
    N.majorant true (.right n) j m * N.fastRadius ^ additiveFastDegree n *
      N.fastRadius ^ additiveFastDegree m
  else 0

private lemma summable_leftTransformEnvelope {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ) :
    Summable (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
      leftTransformEnvelope N K j p.1 p.2) := by
  have hnonneg : ∀ p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ),
      0 ≤ leftTransformEnvelope N K j p.1 p.2 := by
    intro p
    simp only [leftTransformEnvelope]
    split
    · exact mul_nonneg (mul_nonneg (N.majorant_nonnegative true (.left p.1) j p.2)
        (pow_nonneg (le_of_lt N.fast_positive) _)) (pow_nonneg (le_of_lt N.fast_positive) _)
    · exact le_rfl
  have hinner : ∀ m : Fin S.left.count → ℕ,
      Summable (fun n : Fin S.right.count → ℕ => leftTransformEnvelope N K j m n) := by
    intro m
    by_cases hm : leftFixedCharge m ≤ K
    · have hs := (N.summable true (.left m) j).mul_left
        (N.fastRadius ^ additiveFastDegree m)
      exact hs.congr (fun n => by
        simp [leftTransformEnvelope, hm]
        ring_nf
        rfl)
    · simp [leftTransformEnvelope, hm]
  have hfinite : {m : Fin S.left.count → ℕ | ∀ i, m i ≤ K}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_le_nat K)
  have houter : Summable (fun m : Fin S.left.count → ℕ =>
      ∑' n : Fin S.right.count → ℕ, leftTransformEnvelope N K j m n) := by
    apply summable_of_hasFiniteSupport
    refine hfinite.subset ?_
    intro m hm
    by_contra hcoords
    have hcharge : ¬ leftFixedCharge m ≤ K := by
      intro hcharge
      exact hcoords (fun i => leftFixedCharge_coord_le m hcharge i)
    simp only [Function.mem_support] at hm
    simp [leftTransformEnvelope, hcharge] at hm
  exact (summable_prod_of_nonneg hnonneg).2 ⟨hinner, houter⟩

private lemma summable_rightTransformEnvelope {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ) :
    Summable (fun p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) =>
      rightTransformEnvelope N K j p.1 p.2) := by
  have hnonneg : ∀ p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ),
      0 ≤ rightTransformEnvelope N K j p.1 p.2 := by
    intro p
    simp only [rightTransformEnvelope]
    split
    · exact mul_nonneg (mul_nonneg (N.majorant_nonnegative true (.right p.1) j p.2)
        (pow_nonneg (le_of_lt N.fast_positive) _)) (pow_nonneg (le_of_lt N.fast_positive) _)
    · exact le_rfl
  have hinner : ∀ n : Fin S.right.count → ℕ,
      Summable (fun m : Fin S.left.count → ℕ => rightTransformEnvelope N K j n m) := by
    intro n
    by_cases hn : rightFixedCharge n ≤ K
    · have hs := (N.summable true (.right n) j).mul_left
        (N.fastRadius ^ additiveFastDegree n)
      exact hs.congr (fun m => by
        simp [rightTransformEnvelope, hn]
        ring_nf
        rfl)
    · simp [rightTransformEnvelope, hn]
  have hfinite : {n : Fin S.right.count → ℕ | ∀ i, n i ≤ K}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_le_nat K)
  have houter : Summable (fun n : Fin S.right.count → ℕ =>
      ∑' m : Fin S.left.count → ℕ, rightTransformEnvelope N K j n m) := by
    apply summable_of_hasFiniteSupport
    refine hfinite.subset ?_
    intro n hn
    by_contra hcoords
    have hcharge : ¬ rightFixedCharge n ≤ K := by
      intro hcharge
      exact hcoords (fun i => rightFixedCharge_coord_le n hcharge i)
    simp only [Function.mem_support] at hn
    simp [rightTransformEnvelope, hcharge] at hn
  exact (summable_prod_of_nonneg hnonneg).2 ⟨hinner, houter⟩

private lemma chargePure_retained {S : LayerSpec} {K : ℕ} {μ : LayerFastIndex S}
    (hp : chargePure S μ) : chargeRetained S K μ := by
  rcases hp with hleft | hright
  · left
    unfold layerLeftCharge
    simp [hleft]
  · right
    unfold layerRightCharge
    simp [hright]

private lemma norm_fastMonomial_le_radius {S : LayerSpec}
    {E : ComplexSpace (layerFastDimension S)} {r : ℝ} (hr : 0 ≤ r)
    (hE : ‖E‖ ≤ r) (μ : LayerFastIndex S) :
    ‖fastMonomial E μ‖ ≤ r ^ additiveFastDegree μ := by
  have hcoord : ∀ i, ‖E i‖ ≤ r := fun i => (norm_le_pi_norm E i).trans hE
  calc
    ‖fastMonomial E μ‖ = ∏ i : Fin (layerFastDimension S), ‖E i‖ ^ μ i := by
      simp [fastMonomial, norm_prod, norm_pow]
    _ ≤ ∏ i : Fin (layerFastDimension S), r ^ μ i := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact pow_nonneg (norm_nonneg _) _
      · intro i hi
        exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
    _ = r ^ additiveFastDegree μ := by
      rw [Finset.prod_pow_eq_pow_sum]
      rfl

private lemma summable_retainedTransform {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S))
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hE : ‖E‖ < N.fastRadius) :
    Summable (fun μ : LayerFastIndex S =>
      if chargeRetained S K μ then N.transform j μ x * fastMonomial E μ else 0) := by
  let e : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) ≃ LayerFastIndex S :=
    Fin.appendEquiv S.left.count S.right.count
  have hleft := summable_leftTransformEnvelope N K j
  have hright := (summable_rightTransformEnvelope N K j).prod_symm
  have henvelope : Summable (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) =>
      leftTransformEnvelope N K j p.1 p.2 + rightTransformEnvelope N K j p.2 p.1) := by
    exact hleft.add hright
  have hdom : ∀ p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ),
      ‖(if chargeRetained S K (e p) then N.transform j (e p) x * fastMonomial E (e p) else 0)‖ ≤
        leftTransformEnvelope N K j p.1 p.2 + rightTransformEnvelope N K j p.2 p.1 := by
    intro p
    have hleftCharge : layerLeftCharge S (e p) = leftFixedCharge p.1 := by
      change layerLeftCharge S (Fin.append p.1 p.2) = _
      simp [leftFixedCharge, layerLeftCharge, Fin.append_left]
    have hrightCharge : layerRightCharge S (e p) = rightFixedCharge p.2 := by
      change layerRightCharge S (Fin.append p.1 p.2) = _
      simp [rightFixedCharge, layerRightCharge, Fin.append_right]
    have hdeg : additiveFastDegree (e p) = additiveFastDegree p.1 + additiveFastDegree p.2 := by
      change additiveFastDegree (Fin.append p.1 p.2) = _
      simp only [additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    have hmono := norm_fastMonomial_le_radius (le_of_lt N.fast_positive)
      (le_of_lt hE) (e p)
    have hleftMaj : ‖N.transform j (e p) x‖ ≤ N.majorant true (.left p.1) j p.2 := by
      change ‖N.transform j (Fin.append p.1 p.2) x‖ ≤ _
      simpa [LayerTailRequest.index] using N.majorizes true (.left p.1) j p.2 x hx
    have hrightMaj : ‖N.transform j (e p) x‖ ≤ N.majorant true (.right p.2) j p.1 := by
      change ‖N.transform j (Fin.append p.1 p.2) x‖ ≤ _
      simpa [LayerTailRequest.index] using N.majorizes true (.right p.2) j p.1 x hx
    by_cases hret : chargeRetained S K (e p)
    · have hretProof := hret
      rcases hret with hleft | hright
      · have hbound : ‖N.transform j (e p) x * fastMonomial E (e p)‖ ≤
            N.majorant true (.left p.1) j p.2 *
              N.fastRadius ^ additiveFastDegree p.1 * N.fastRadius ^ additiveFastDegree p.2 := by
          calc
            _ ≤ ‖N.transform j (e p) x‖ * ‖fastMonomial E (e p)‖ := norm_mul_le _ _
            _ ≤ N.majorant true (.left p.1) j p.2 * N.fastRadius ^ additiveFastDegree (e p) :=
              mul_le_mul hleftMaj hmono (norm_nonneg _) (N.majorant_nonnegative true (.left p.1) j p.2)
            _ = _ := by rw [hdeg, pow_add]; ring
        have hfixed : leftFixedCharge p.1 ≤ K := by
          rw [← hleftCharge]
          exact hleft
        have henv : leftTransformEnvelope N K j p.1 p.2 =
            N.majorant true (.left p.1) j p.2 *
              N.fastRadius ^ additiveFastDegree p.1 * N.fastRadius ^ additiveFastDegree p.2 := by
          simp [leftTransformEnvelope, hfixed]
        rw [if_pos hretProof, henv]
        calc
          _ ≤ N.majorant true (.left p.1) j p.2 *
              N.fastRadius ^ additiveFastDegree p.1 * N.fastRadius ^ additiveFastDegree p.2 := hbound
          _ ≤ _ + _ := le_add_of_nonneg_right (by
              simp only [rightTransformEnvelope]
              split
              · exact mul_nonneg (mul_nonneg (N.majorant_nonnegative true (.right p.2) j p.1)
                  (pow_nonneg (le_of_lt N.fast_positive) _)) (pow_nonneg (le_of_lt N.fast_positive) _)
              · exact le_rfl)
      · have hbound : ‖N.transform j (e p) x * fastMonomial E (e p)‖ ≤
            N.majorant true (.right p.2) j p.1 *
              N.fastRadius ^ additiveFastDegree p.2 * N.fastRadius ^ additiveFastDegree p.1 := by
          calc
            _ ≤ ‖N.transform j (e p) x‖ * ‖fastMonomial E (e p)‖ := norm_mul_le _ _
            _ ≤ N.majorant true (.right p.2) j p.1 * N.fastRadius ^ additiveFastDegree (e p) :=
              mul_le_mul hrightMaj hmono (norm_nonneg _) (N.majorant_nonnegative true (.right p.2) j p.1)
            _ = _ := by rw [hdeg, pow_add]; ring
        have hfixed : rightFixedCharge p.2 ≤ K := by
          rw [← hrightCharge]
          exact hright
        have henv : rightTransformEnvelope N K j p.2 p.1 =
            N.majorant true (.right p.2) j p.1 *
              N.fastRadius ^ additiveFastDegree p.2 * N.fastRadius ^ additiveFastDegree p.1 := by
          simp [rightTransformEnvelope, hfixed]
        rw [if_pos hretProof]
        calc
          _ ≤ N.majorant true (.right p.2) j p.1 *
              N.fastRadius ^ additiveFastDegree p.2 * N.fastRadius ^ additiveFastDegree p.1 := hbound
          _ = rightTransformEnvelope N K j p.2 p.1 := henv.symm
          _ ≤ _ + _ := le_add_of_nonneg_left (by
              simp only [leftTransformEnvelope]
              split
              · exact mul_nonneg (mul_nonneg (N.majorant_nonnegative true (.left p.1) j p.2)
                  (pow_nonneg (le_of_lt N.fast_positive) _)) (pow_nonneg (le_of_lt N.fast_positive) _)
              · exact le_rfl)
    · have hleftFalse : ¬ leftFixedCharge p.1 ≤ K := by
        intro h
        exact hret (Or.inl (by rw [hleftCharge]; exact h))
      have hrightFalse : ¬ rightFixedCharge p.2 ≤ K := by
        intro h
        exact hret (Or.inr (by rw [hrightCharge]; exact h))
      simp [hret, leftTransformEnvelope, rightTransformEnvelope, hleftFalse, hrightFalse]
  apply e.summable_iff.mp
  exact Summable.of_norm_bounded henvelope hdom


/- Proof sketch. Pure indices are retained (`chargePure S μ → chargeRetained S K μ`: a vanishing side has charge `0 ≤ K`). Termwise `(if retained then a else 0) = (if pure then a else 0) + (if retained ∧ ¬pure then a else 0)`. Both families are summable for `x` in the box and `‖E‖ < N.fastRadius`: dominate by the retained family, which is a finite union of fixed-side tails (finitely many left parts `m` with `layerLeftCharge ≤ K`, since weights are positive, and right parts `n`), each summable by `N.majorizes true` and `N.summable true` with `‖fastMonomial E μ‖ ≤ max 1 N.fastRadius ^ … * N.fastRadius ^ additiveFastDegree ν` (as in `ChargeTransformAnalytic.lean`); `Summable.of_norm_bounded`. Then `tsum_add`, `mul_add`, `Finset.sum_add_distrib`. -/
/-- On the normalization box and fast disk the reduced transform is the sum of its pure one-side tails and its mixed retained monomials. -/
theorem chargeTransform_eq_pure_add_mixed {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
      (4 * N.stateRadius) (4 * N.parameterRadius))
    {E : ComplexSpace (layerFastDimension S)} (hE : ‖E‖ < N.fastRadius) (h : ℂ) :
    chargeTransform N K J x E h = chargePureTransform N J x E h + chargeMixedTransform N K J x E h := by
  let retainedTerm (j : ℕ) (μ : LayerFastIndex S) :=
    if chargeRetained S K μ then N.transform j μ x * fastMonomial E μ else 0
  let pureTerm (j : ℕ) (μ : LayerFastIndex S) :=
    if chargePure S μ then N.transform j μ x * fastMonomial E μ else 0
  let mixedTerm (j : ℕ) (μ : LayerFastIndex S) :=
    if chargeRetained S K μ ∧ ¬ chargePure S μ then
      N.transform j μ x * fastMonomial E μ else 0
  have hretained (j : ℕ) : Summable (retainedTerm j) := by
    exact summable_retainedTransform N K j x E hx hE
  have hpureBound (j : ℕ) (μ : LayerFastIndex S) :
      ‖pureTerm j μ‖ ≤ ‖retainedTerm j μ‖ := by
    by_cases hp : chargePure S μ
    · have hr := chargePure_retained (K := K) hp
      simp [pureTerm, retainedTerm, hp, hr]
    · simp [pureTerm, hp]
  have hmixedBound (j : ℕ) (μ : LayerFastIndex S) :
      ‖mixedTerm j μ‖ ≤ ‖retainedTerm j μ‖ := by
    by_cases hm : chargeRetained S K μ ∧ ¬ chargePure S μ
    · rcases hm with ⟨hr, hp⟩
      simp [mixedTerm, retainedTerm, hr, hp]
    · simp [mixedTerm, hm]
  have hpureSummable (j : ℕ) : Summable (pureTerm j) := by
    exact Summable.of_norm_bounded (hretained j).norm (hpureBound j)
  have hmixedSummable (j : ℕ) : Summable (mixedTerm j) := by
    exact Summable.of_norm_bounded (hretained j).norm (hmixedBound j)
  have hterm (j : ℕ) (μ : LayerFastIndex S) :
      retainedTerm j μ = pureTerm j μ + mixedTerm j μ := by
    by_cases hp : chargePure S μ
    · have hr := chargePure_retained (K := K) hp
      simp [retainedTerm, pureTerm, mixedTerm, hp, hr]
    · by_cases hr : chargeRetained S K μ
      · simp [retainedTerm, pureTerm, mixedTerm, hp, hr]
      · simp [retainedTerm, pureTerm, mixedTerm, hp, hr]
  have htsum (j : ℕ) :
      (∑' μ, retainedTerm j μ) = (∑' μ, pureTerm j μ) + (∑' μ, mixedTerm j μ) := by
    rw [← (hpureSummable j).tsum_add (hmixedSummable j)]
    exact tsum_congr (hterm j)
  change
    (∑ j ∈ Finset.range J, h ^ j * ∑' μ, retainedTerm j μ) =
      (∑ j ∈ Finset.range J, h ^ j * ∑' μ, pureTerm j μ) +
        ∑ j ∈ Finset.range J, h ^ j * ∑' μ, mixedTerm j μ
  calc
    (∑ j ∈ Finset.range J, h ^ j * ∑' μ, retainedTerm j μ) =
        ∑ j ∈ Finset.range J,
          (h ^ j * ∑' μ, pureTerm j μ + h ^ j * ∑' μ, mixedTerm j μ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [htsum j, mul_add]
    _ = (∑ j ∈ Finset.range J, h ^ j * ∑' μ, pureTerm j μ) +
        ∑ j ∈ Finset.range J, h ^ j * ∑' μ, mixedTerm j μ := by
      exact Finset.sum_add_distrib

end Hilbert16.OneRateLayers
