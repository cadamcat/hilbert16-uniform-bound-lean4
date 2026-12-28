import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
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
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Summability of the retained formal coefficients
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem retained_additiveFastDegree_append {a b : ℕ}
    (m : Fin a → ℕ) (n : Fin b → ℕ) :
    additiveFastDegree (Fin.append m n) = additiveFastDegree m + additiveFastDegree n := by
  simp only [additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/- Proof sketch. A retained `μ` has `layerLeftCharge S μ ≤ K` or `layerRightCharge S μ ≤ K`. Weights are positive (`S.left.positive`), so the left part `μ ∘ Fin.castAdd _` then lies in the finite set `A = {m : Fin S.left.count → Fin (K + 1)}` (each entry `≤ K`), and `μ = (LayerTailRequest.left m).index ν` with `ν = μ ∘ Fin.natAdd _` (likewise on the right). Bound the family by the finite sum over `m ∈ A` of `N.majorant kind (.left m) j ν * N.fastRadius ^ additiveFastDegree ν * max 1 N.fastRadius ^ (S.left.count * K)` (and the right analogue), using `N.majorizes` (`hx`) and `additiveFastDegree (Fin.append m ν) = additiveFastDegree m + additiveFastDegree ν` (`Fin.sum_univ_add`); each is summable by `N.summable` after the injective reindexing `ν ↦ Fin.append m ν` (`Summable.comp_injective`/`Function.Injective.summable_iff` on the support), and conclude with `Summable.of_nonneg_of_le` applied to the indicator split over the finitely many `m` (`summable_sum`). -/
/-- At a point of the normalization box, the retained transform and drift coefficients are absolutely summable on the fast disk. -/
theorem summable_retained_coefficients {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (kind : Bool) (j : ℕ)
    {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
      (4 * N.stateRadius) (4 * N.parameterRadius)) :
    Summable (fun μ : LayerFastIndex S => ‖if chargeRetained S K μ then
      (if kind then N.transform j μ x else N.drift j μ x) else 0‖ *
        N.fastRadius ^ additiveFastDegree μ) := by
  let leftPart : LayerFastIndex S → (Fin S.left.count → ℕ) :=
    fun μ i => μ (Fin.castAdd S.right.count i)
  let rightPart : LayerFastIndex S → (Fin S.right.count → ℕ) :=
    fun μ i => μ (Fin.natAdd S.left.count i)
  let leftMajorant : (Fin S.left.count → Fin (K + 1)) →
      (Fin S.right.count → ℕ) → ℝ := fun a ν =>
    N.majorant kind (.left (fun i => (a i).val)) j ν
  let rightMajorant : (Fin S.right.count → Fin (K + 1)) →
      (Fin S.left.count → ℕ) → ℝ := fun a ν =>
    N.majorant kind (.right (fun i => (a i).val)) j ν
  let leftTail : (Fin S.left.count → Fin (K + 1)) → LayerFastIndex S → ℝ :=
    fun a μ =>
      if leftPart μ = fun i => (a i).val then
        leftMajorant a (rightPart μ) *
          N.fastRadius ^ additiveFastDegree μ
      else 0
  let rightTail : (Fin S.right.count → Fin (K + 1)) → LayerFastIndex S → ℝ :=
    fun a μ =>
      if rightPart μ = fun i => (a i).val then
        rightMajorant a (leftPart μ) *
          N.fastRadius ^ additiveFastDegree μ
      else 0
  let leftEnvelope : LayerFastIndex S → ℝ := fun μ =>
    ∑ a : (Fin S.left.count → Fin (K + 1)), leftTail a μ
  let rightEnvelope : LayerFastIndex S → ℝ := fun μ =>
    ∑ a : (Fin S.right.count → Fin (K + 1)), rightTail a μ
  let target : LayerFastIndex S → ℝ := fun μ =>
    ‖if chargeRetained S K μ then
      (if kind then N.transform j μ x else N.drift j μ x) else 0‖ *
        N.fastRadius ^ additiveFastDegree μ
  have hsplit (μ : LayerFastIndex S) : Fin.append (leftPart μ) (rightPart μ) = μ := by
    exact Fin.append_castAdd_natAdd
  have hleftTail : ∀ a, Summable (leftTail a) := by
    intro a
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
      rw [retained_additiveFastDegree_append, pow_add]
      ring
    have htail : Summable (fun ν : Fin S.right.count → ℕ =>
        leftMajorant a ν * N.fastRadius ^ additiveFastDegree ν) := by
      simpa [leftMajorant, m, LayerTailRequest.dimension] using N.summable kind (.left m) j
    have hcomp' : Summable (fun ν => leftTail a (embed ν)) := by
      rw [hcomp]
      exact htail.mul_left (N.fastRadius ^ additiveFastDegree m)
    exact (Function.Injective.summable_iff hinj hzero).mp hcomp'
  have hrightTail : ∀ a, Summable (rightTail a) := by
    intro a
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
      rw [retained_additiveFastDegree_append, pow_add]
      ring
    have htail : Summable (fun ν : Fin S.left.count → ℕ =>
        rightMajorant a ν * N.fastRadius ^ additiveFastDegree ν) := by
      simpa [rightMajorant, m, LayerTailRequest.dimension] using N.summable kind (.right m) j
    have hcomp' : Summable (fun ν => rightTail a (embed ν)) := by
      rw [hcomp]
      exact htail.mul_left (N.fastRadius ^ additiveFastDegree m)
    exact (Function.Injective.summable_iff hinj hzero).mp hcomp'
  have hleftEnvelope : Summable leftEnvelope := by
    dsimp [leftEnvelope]
    exact summable_sum (s := Finset.univ) fun a _ => hleftTail a
  have hrightEnvelope : Summable rightEnvelope := by
    dsimp [rightEnvelope]
    exact summable_sum (s := Finset.univ) fun a _ => hrightTail a
  have hleftTail_nonneg (a μ) : 0 ≤ leftTail a μ := by
    simp only [leftTail, leftMajorant]
    split_ifs
    · exact mul_nonneg (N.majorant_nonnegative kind _ j _) (pow_nonneg N.fast_positive.le _)
    · exact le_rfl
  have hrightTail_nonneg (a μ) : 0 ≤ rightTail a μ := by
    simp only [rightTail, rightMajorant]
    split_ifs
    · exact mul_nonneg (N.majorant_nonnegative kind _ j _) (pow_nonneg N.fast_positive.le _)
    · exact le_rfl
  have hleftEnvelope_nonneg (μ) : 0 ≤ leftEnvelope μ :=
    Finset.sum_nonneg fun a _ => hleftTail_nonneg a μ
  have hrightEnvelope_nonneg (μ) : 0 ≤ rightEnvelope μ :=
    Finset.sum_nonneg fun a _ => hrightTail_nonneg a μ
  have hbound : ∀ μ, target μ ≤ leftEnvelope μ + rightEnvelope μ := by
    intro μ
    by_cases hret : chargeRetained S K μ
    · rcases hret with hleft | hright
      · have hcoord : ∀ i, leftPart μ i ≤ K := by
          intro i
          have hterm : μ (Fin.castAdd S.right.count i) ≤ layerLeftCharge S μ := by
            unfold layerLeftCharge
            calc
              μ (Fin.castAdd S.right.count i) = 1 * μ (Fin.castAdd S.right.count i) := by simp
              _ ≤ S.left.weight i * μ (Fin.castAdd S.right.count i) := by
                apply Nat.mul_le_mul_right
                have hw : 1 ≤ S.left.weight i := Nat.succ_le_of_lt (S.left.positive i)
                exact hw
              _ ≤ ∑ k, S.left.weight k * μ (Fin.castAdd S.right.count k) :=
                Finset.single_le_sum
                  (fun k _ => Nat.zero_le (S.left.weight k * μ (Fin.castAdd S.right.count k)))
                  (Finset.mem_univ i)
          exact hterm.trans hleft
        let a : Fin S.left.count → Fin (K + 1) :=
          fun i => ⟨leftPart μ i, Nat.lt_succ_of_le (hcoord i)⟩
        have ha : leftPart μ = fun i => (a i).val := by
          funext i
          simp [a]
        have hmajor : ‖if kind then N.transform j μ x else N.drift j μ x‖ ≤
            N.majorant kind (.left (leftPart μ)) j (rightPart μ) := by
          have h := N.majorizes kind (.left (leftPart μ)) j (rightPart μ) x hx
          simpa only [LayerTailRequest.index, hsplit μ] using h
        have hterm : leftTail a μ = N.majorant kind (.left (leftPart μ)) j (rightPart μ) *
            N.fastRadius ^ additiveFastDegree μ := by
          dsimp [leftTail]
          rw [if_pos ha]
        have hsel : leftTail a μ ≤ leftEnvelope μ := by
          dsimp [leftEnvelope]
          exact Finset.single_le_sum (fun b _ => hleftTail_nonneg b μ) (Finset.mem_univ a)
        calc
          target μ = ‖if kind then N.transform j μ x else N.drift j μ x‖ *
              N.fastRadius ^ additiveFastDegree μ := by
            change ‖if chargeRetained S K μ then
              (if kind then N.transform j μ x else N.drift j μ x) else 0‖ *
                N.fastRadius ^ additiveFastDegree μ = _
            rw [if_pos (show chargeRetained S K μ from Or.inl hleft)]
          _ ≤ leftTail a μ := by
            rw [hterm]
            exact mul_le_mul_of_nonneg_right hmajor (pow_nonneg N.fast_positive.le _)
          _ ≤ leftEnvelope μ := hsel
          _ ≤ leftEnvelope μ + rightEnvelope μ := le_add_of_nonneg_right (hrightEnvelope_nonneg μ)
      · have hcoord : ∀ i, rightPart μ i ≤ K := by
          intro i
          have hterm : μ (Fin.natAdd S.left.count i) ≤ layerRightCharge S μ := by
            unfold layerRightCharge
            calc
              μ (Fin.natAdd S.left.count i) = 1 * μ (Fin.natAdd S.left.count i) := by simp
              _ ≤ S.right.weight i * μ (Fin.natAdd S.left.count i) := by
                apply Nat.mul_le_mul_right
                have hw : 1 ≤ S.right.weight i := Nat.succ_le_of_lt (S.right.positive i)
                exact hw
              _ ≤ ∑ k, S.right.weight k * μ (Fin.natAdd S.left.count k) :=
                Finset.single_le_sum
                  (fun k _ => Nat.zero_le (S.right.weight k * μ (Fin.natAdd S.left.count k)))
                  (Finset.mem_univ i)
          exact hterm.trans hright
        let a : Fin S.right.count → Fin (K + 1) :=
          fun i => ⟨rightPart μ i, Nat.lt_succ_of_le (hcoord i)⟩
        have ha : rightPart μ = fun i => (a i).val := by
          funext i
          simp [a]
        have hmajor : ‖if kind then N.transform j μ x else N.drift j μ x‖ ≤
            N.majorant kind (.right (rightPart μ)) j (leftPart μ) := by
          have h := N.majorizes kind (.right (rightPart μ)) j (leftPart μ) x hx
          simpa only [LayerTailRequest.index, hsplit μ] using h
        have hterm : rightTail a μ = N.majorant kind (.right (rightPart μ)) j (leftPart μ) *
            N.fastRadius ^ additiveFastDegree μ := by
          dsimp [rightTail]
          rw [if_pos ha]
        have hsel : rightTail a μ ≤ rightEnvelope μ := by
          dsimp [rightEnvelope]
          exact Finset.single_le_sum (fun b _ => hrightTail_nonneg b μ) (Finset.mem_univ a)
        calc
          target μ = ‖if kind then N.transform j μ x else N.drift j μ x‖ *
              N.fastRadius ^ additiveFastDegree μ := by
            change ‖if chargeRetained S K μ then
              (if kind then N.transform j μ x else N.drift j μ x) else 0‖ *
                N.fastRadius ^ additiveFastDegree μ = _
            rw [if_pos (show chargeRetained S K μ from Or.inr hright)]
          _ ≤ rightTail a μ := by
            rw [hterm]
            exact mul_le_mul_of_nonneg_right hmajor (pow_nonneg N.fast_positive.le _)
          _ ≤ rightEnvelope μ := hsel
          _ ≤ leftEnvelope μ + rightEnvelope μ := le_add_of_nonneg_left (hleftEnvelope_nonneg μ)
    · change ‖if chargeRetained S K μ then
        (if kind then N.transform j μ x else N.drift j μ x) else 0‖ *
          N.fastRadius ^ additiveFastDegree μ ≤ _
      rw [if_neg hret]
      simpa using add_nonneg (hleftEnvelope_nonneg μ) (hrightEnvelope_nonneg μ)
  change Summable target
  exact Summable.of_nonneg_of_le (fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg N.fast_positive.le _))
    hbound (hleftEnvelope.add hrightEnvelope)

end Hilbert16.OneRateLayers
