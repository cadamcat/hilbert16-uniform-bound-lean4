import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallPrefactorBound
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRetainedBound
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallSlotShiftBound
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallStageBasic
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
/-!
# A uniform bound of the stage-false small-damping value near separated ratios
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The retained component prefactor over the component prefactor grows at most like a fixed power of `max 4 δ⁻¹`. -/
private theorem smallBin_componentRatio_le (S : MixedSpec) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
      max 1 (mixedRetainedComponentPrefactor S ν δ / mixedSmallComponentPrefactor S ν) ≤
        K * (max 4 δ⁻¹) ^ N := by
  set L : ℕ := pairProductLowCount S.fastLower (2 * ν + 1) with hL
  set c : ℕ := mixedSmallClusterBound S ν with hc
  set A0 : ℝ := max 1 (mixedSmallInnerPrefactor S ν) with hA0
  set Sig : ℝ := ∑ q ∈ Finset.range (c + 1), (1 + |mixedPolynomialLoss q|) with hSig
  set Y : ℝ := mixedSmallComponentPrefactor S ν with hY
  have hA0pos : 0 ≤ A0 := le_trans zero_le_one (le_max_left _ _)
  have hSig0 : 0 ≤ Sig := Finset.sum_nonneg fun q _ => by positivity
  refine ⟨1 + A0 * (L.factorial : ℝ) * Sig * |Y⁻¹|, L + c, by positivity, ?_⟩
  intro δ hδ
  set X : ℝ := max 4 δ⁻¹ with hX
  have hX1 : 1 ≤ X := le_trans (by norm_num) (le_max_left _ _)
  have hX0 : 0 ≤ X := le_trans zero_le_one hX1
  have hbase : max 1 (max (max 1 δ⁻¹) (4 / (2 * ν + 1))) ≤ X := by
    have h4 : 4 / (2 * ν + 1) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine max_le (hX1) (max_le (max_le hX1 (le_max_right _ _)) (h4.trans (le_max_left _ _)))
  have hpp : pairProductPrefactor S.fastLower 4 (2 * ν + 1) (max 1 δ⁻¹) ≤ X ^ L * (L.factorial : ℝ) := by
    unfold pairProductPrefactor
    rw [← hL]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
  have hfact1 : (1 : ℝ) ≤ L.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero L)
  have hXL1 : 1 ≤ X ^ L * (L.factorial : ℝ) := by
    have := one_le_pow₀ (n := L) hX1
    nlinarith
  have hmaxpp : max 1 (pairProductPrefactor S.fastLower 4 (2 * ν + 1) (max 1 δ⁻¹)) ≤ X ^ L * (L.factorial : ℝ) :=
    max_le hXL1 hpp
  have hRet : mixedRetainedComponentPrefactor S ν δ ≤ A0 * (L.factorial : ℝ) * Sig * X ^ (L + c) := by
    unfold mixedRetainedComponentPrefactor mixedRetainedWeakPrefactor
    rw [← hA0, ← hc, ← hSig, ← hX]
    calc A0 * max 1 (pairProductPrefactor S.fastLower 4 (2 * ν + 1) (max 1 δ⁻¹)) * X ^ c * Sig
        ≤ A0 * (X ^ L * (L.factorial : ℝ)) * X ^ c * Sig := by gcongr
      _ = A0 * (L.factorial : ℝ) * Sig * X ^ (L + c) := by rw [pow_add]; ring
  have hRet0 : 0 ≤ mixedRetainedComponentPrefactor S ν δ := by
    unfold mixedRetainedComponentPrefactor
    have : 0 ≤ ∑ q ∈ Finset.range (mixedSmallClusterBound S ν + 1), (1 + |mixedPolynomialLoss q|) :=
      Finset.sum_nonneg fun q _ => by positivity
    have h1 : 0 ≤ max 1 (mixedSmallInnerPrefactor S ν) := le_trans zero_le_one (le_max_left _ _)
    have h2 : 0 ≤ max 1 (mixedRetainedWeakPrefactor S ν δ) := le_trans zero_le_one (le_max_left _ _)
    have h3 : 0 ≤ (max 4 δ⁻¹) ^ mixedSmallClusterBound S ν := pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _
    positivity
  have hXN1 : 1 ≤ X ^ (L + c) := one_le_pow₀ hX1
  have hdiv : mixedRetainedComponentPrefactor S ν δ / Y ≤ A0 * (L.factorial : ℝ) * Sig * |Y⁻¹| * X ^ (L + c) := by
    rw [div_eq_mul_inv]
    calc mixedRetainedComponentPrefactor S ν δ * Y⁻¹ ≤ mixedRetainedComponentPrefactor S ν δ * |Y⁻¹| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hRet0
      _ ≤ (A0 * (L.factorial : ℝ) * Sig * X ^ (L + c)) * |Y⁻¹| :=
          mul_le_mul_of_nonneg_right hRet (abs_nonneg _)
      _ = A0 * (L.factorial : ℝ) * Sig * |Y⁻¹| * X ^ (L + c) := by ring
  have hK0 : 0 ≤ A0 * (L.factorial : ℝ) * Sig * |Y⁻¹| := by positivity
  refine max_le ?_ ?_
  · nlinarith
  · nlinarith

/-- At a point of the stage-false joint wide room whose retained ratio is `poleδ`-separated, the base value is at most a
fixed constant times a fixed power of `max 4 δ''⁻¹`, `δ'' = poleδ ‖h‖ / D` the low margin.
Source: `08-mixed.tex:546–570,691–705`. -/
private theorem smallBin_falseBase_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ (B₀ : ℝ) (N : ℕ), 0 ≤ B₀ ∧ ∀ (p : ℤ)
      (q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) (poleδ : ℝ),
      q ∈ smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p → 0 < poleδ →
      (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value q.1) poleδ →
      ‖smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν false p q.1 q.2‖ ≤
        B₀ * (max 4 (poleδ * ‖smallInverseRatio g (fastExtension D) q.1‖ / (mixedRateDenominator S : ℝ))⁻¹) ^ N := by
  classical
  obtain ⟨K₁, N, hK₁, hratio⟩ := smallBin_componentRatio_le S ν hν
  obtain ⟨Kp, hKp, hpref⟩ := smallBin_clockPrefactor_sum_le g ν
  let β := mixedContourBase (mixedRoomData S)
  let rI := 2 * G.inputRadius / (64 * β)
  let freeBound := ‖(S.stateCenter : ℂ)‖ + rI
  let T₀ : ℝ := ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i
  have hT₀ : 0 ≤ T₀ := tsum_nonneg (I.actual.majorant_nonnegative ν)
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hrI : 0 ≤ rI := div_nonneg (mul_nonneg (by norm_num) G.input_positive.le) (by positivity)
  have hfree0 : 0 ≤ freeBound := add_nonneg (norm_nonneg _) hrI
  refine ⟨freeBound + Kp * K₁ * T₀, N, by positivity, ?_⟩
  intro p q poleδ hq hpoleδ hpole
  set h : ℂ := smallInverseRatio g (fastExtension D) q.1 with hhdef
  set X : ℝ := max 4 (poleδ * ‖h‖ / (mixedRateDenominator S : ℝ))⁻¹ with hX
  have hX1 : 1 ≤ X := le_trans (by norm_num) (le_max_left _ _)
  have hXN : 1 ≤ X ^ N := one_le_pow₀ hX1
  have hq' := hq
  obtain ⟨_hordinary, hcoeff, hslots, _hnum, _hden, hstage, _hfloor⟩ := hq'
  obtain ⟨hinvSlot, _hHnorm, _hHsector, _hbudget, _hadm⟩ := hstage rfl
  have hDpos : (0 : ℝ) < mixedRateDenominator S := by exact_mod_cast I.costs.denominator_positive
  have hhne : h ≠ 0 := by
    rw [hhdef, smallBinS_inverseRatio_eq g (fastExtension D) q.1]
    have hslot2 : ∀ t, ‖q.1.1 t‖ ≤ 2 * κ.slot := fun t => (hslots t).le
    have hθ0 := smallBinS_theta_le g κ 0 q.1.1 hslot2
    have hθ1 := smallBinS_theta_le g κ 1 q.1.1 hslot2
    have h2 : 2 * κ.slot / (8 * κ.slot) = 1 / 4 := by
      have := κ.slot_pos.ne'
      field_simp
      ring
    rw [h2] at hθ0 hθ1
    have hne : ∀ s : ℂ, ‖s‖ ≤ 1 / 4 → (1 : ℂ) + s ≠ 0 := by
      intro s hs h0
      have : s = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at hs
      norm_num at hs
    have hunit : g.ratioUnit (fastExtension D) q.1.2 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at _hfloor
      linarith [κ.cutoff_pos]
    exact div_ne_zero (mul_ne_zero hinvSlot (hne _ hθ1)) (mul_ne_zero hunit (hne _ hθ0))
  have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hhne
  have hδ''pos : 0 < poleδ * ‖h‖ / (mixedRateDenominator S : ℝ) := by positivity
  have hrs : ∀ l, ‖smallRetainedSum S ν l (fastCutoff κ.cutoff p) (h, (fastSlotAt g q.1.1 .shift trivial, q.2))‖ ≤
      K₁ * X ^ N * T₀ := by
    intro l
    have h1 := smallBin_retainedSum_norm_le G g I κ (fastChartData A) ν p l hν hq poleδ hpoleδ hpole
    have h2 := hratio _ hδ''pos
    calc _ ≤ max 1 (mixedRetainedComponentPrefactor S ν (poleδ * ‖h‖ / (mixedRateDenominator S : ℝ)) /
            mixedSmallComponentPrefactor S ν) * T₀ := h1
      _ ≤ K₁ * X ^ N * T₀ := mul_le_mul_of_nonneg_right h2 hT₀
  have hslot1 : ∀ t, ‖q.1.1 t‖ ≤ 1 := fun t => (hslots t).le.trans (by linarith [κ.slot_le])
  have hθ : ∀ c : Fin 2, ‖smallTheta g c q.1.1‖ ≤ 1 / 2 := by
    intro c
    have := smallBinS_theta_le g κ c q.1.1 (fun t => (hslots t).le)
    have h2 : 2 * κ.slot / (8 * κ.slot) = 1 / 4 := by
      have := κ.slot_pos.ne'
      field_simp
      ring
    rw [h2] at this
    linarith
  have hKpq := hpref q.1.1 hslot1 (hθ 0) (hθ 1)
  have hDv : ‖fastSlotAt g q.1.1 .shift trivial‖ ≤ 1 := by
    simpa [fastSlotAt] using hslot1 _
  have hstate : ‖q.2.2.2.1‖ ≤ freeBound := by
    have hbox : q.2 ∈ mixedCoefficientBox S (2 * G.amplitude / (64 * β)) rI (2 * G.parameterRadius / (64 * β)) := by
      simpa [mixedSmallCoefficientRoom, β, rI] using hcoeff
    simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hbox
    have hi : ‖q.2.2.2.1 - (S.stateCenter : ℂ)‖ < rI := hbox.2.2.1
    have heq : q.2.2.2.1 = (q.2.2.2.1 - (S.stateCenter : ℂ)) + (S.stateCenter : ℂ) := by abel
    rw [heq]
    have hle := norm_add_le (q.2.2.2.1 - (S.stateCenter : ℂ)) ((S.stateCenter : ℂ))
    dsimp only [freeBound]
    linarith
  have hfree : ‖smallFreeTerm S ν (fastSlotAt g q.1.1 .shift trivial) q.2‖ ≤ freeBound := by
    by_cases hν0 : ν = 0
    · cases hd : S.damped with
      | false =>
          simp [smallFreeTerm, hν0, hd]
          exact hstate
      | true =>
          simp [smallFreeTerm, hν0, hd]
          have hpow : ‖fastSlotAt g q.1.1 .shift trivial‖ ^ mixedRateDenominator S ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) hDv
          calc ‖fastSlotAt g q.1.1 .shift trivial‖ ^ mixedRateDenominator S * ‖q.2.2.2.1‖
              ≤ 1 * ‖q.2.2.2.1‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
            _ = ‖q.2.2.2.1‖ := one_mul _
            _ ≤ freeBound := hstate
    · simp [smallFreeTerm, hν0, norm_zero]
      exact hfree0
  by_cases hcharge : ν ∈ smallChargeSet S
  · have hval : smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν false p q.1 q.2 =
        smallFreeTerm S ν (fastSlotAt g q.1.1 .shift trivial) q.2 +
          smallChargeFactor g ν q.1.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l q.1.1 *
              smallRetainedSum S ν l (fastCutoff κ.cutoff p) (h, (fastSlotAt g q.1.1 .shift trivial, q.2)) := by
      simp [smallBaseValueAt, hcharge, hhdef]
    rw [hval]
    have hsum : ‖smallChargeFactor g ν q.1.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l q.1.1 *
          smallRetainedSum S ν l (fastCutoff κ.cutoff p) (h, (fastSlotAt g q.1.1 .shift trivial, q.2))‖ ≤
        Kp * (K₁ * X ^ N * T₀) := by
      rw [norm_mul]
      have h1 : ‖∑ l ∈ Finset.range (mixedSmallClusterBound S ν), smallClockPrefactor g ν l q.1.1 *
            smallRetainedSum S ν l (fastCutoff κ.cutoff p) (h, (fastSlotAt g q.1.1 .shift trivial, q.2))‖ ≤
          (∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l q.1.1‖) *
            (K₁ * X ^ N * T₀) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hrs l) (norm_nonneg _)
      calc ‖smallChargeFactor g ν q.1.1‖ *
            ‖∑ l ∈ Finset.range (mixedSmallClusterBound S ν), smallClockPrefactor g ν l q.1.1 *
              smallRetainedSum S ν l (fastCutoff κ.cutoff p) (h, (fastSlotAt g q.1.1 .shift trivial, q.2))‖
          ≤ ‖smallChargeFactor g ν q.1.1‖ *
            ((∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l q.1.1‖) *
              (K₁ * X ^ N * T₀)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (‖smallChargeFactor g ν q.1.1‖ *
              ∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l q.1.1‖) *
            (K₁ * X ^ N * T₀) := by ring
        _ ≤ Kp * (K₁ * X ^ N * T₀) := mul_le_mul_of_nonneg_right hKpq (by positivity)
    calc _ ≤ ‖smallFreeTerm S ν (fastSlotAt g q.1.1 .shift trivial) q.2‖ +
          ‖smallChargeFactor g ν q.1.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l q.1.1 *
              smallRetainedSum S ν l (fastCutoff κ.cutoff p) (h, (fastSlotAt g q.1.1 .shift trivial, q.2))‖ :=
          norm_add_le _ _
      _ ≤ freeBound + Kp * (K₁ * X ^ N * T₀) := add_le_add hfree hsum
      _ ≤ freeBound * X ^ N + Kp * K₁ * T₀ * X ^ N := by nlinarith [mul_nonneg hKp (mul_nonneg hK₁ hT₀)]
      _ = (freeBound + Kp * K₁ * T₀) * X ^ N := by ring
  · have hval : smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν false p q.1 q.2 = 0 := by
      simp [smallBaseValueAt, hcharge]
    rw [hval, norm_zero]
    positivity

/-- The retained radius is positive and at most `1/4`. -/
private theorem smallBinF_retainedRadius_bounds (S : MixedSpec) :
    0 < mixedRetainedRadius S ∧ mixedRetainedRadius S ≤ 1 / 4 := by
  have hneg : 0 ≤ mixedNegativeSlopeConstant S := by
    unfold mixedNegativeSlopeConstant
    positivity
  unfold mixedRetainedRadius
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- `8 (1 + σ)` times the inverse-ratio radius is the retained radius. -/
private theorem smallBinF_poleInverseRadius_bounds (S : MixedSpec) (ν : ℝ) :
    0 < smallPoleInverseRadius S ν ∧
      8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * smallPoleInverseRadius S ν = mixedRetainedRadius S := by
  obtain ⟨hR0, -⟩ := smallBinF_retainedRadius_bounds S
  have hσ : (0 : ℝ) ≤ mixedSmallSlopeShift S ν := Nat.cast_nonneg _
  unfold smallPoleInverseRadius
  refine ⟨by positivity, ?_⟩
  field_simp

set_option maxHeartbeats 8000000 in
/-- Before the ratio node the jet along a word of the small-damping value is at most `M₀ W^N₀ δ^{-N₀}`, uniformly in
the bin, at points of the `3/2` chart ball with slots at most `3/2` the slot radius, a nonzero inverse slot, an inverse
ratio `h` in twice the retained sector and inside half the slope budget, and a retained ratio `C = 1/h` of modulus at
most `W` that is `δ`-separated from the pole lattices. Source: `08-mixed.tex:546–570,646–675,691–705,1130–1135`.

Proof. Write `E := fastExtension D`, `Y := fastChartData A`, `h := smallInverseRatio g E y`,
`c := (fastPoleRatio g E).value y = h⁻¹` (`smallValue_low_pole`-type identity, as `smallSumBound_ratioValue_eq_inverse`
in SmallTransition/RetainedSummable.lean). (i) Jets: `smallValue … y = mixedOutputJet C (smallValueShift … y) word 0`;
apply `norm_mixedOutputJet_le` (FastJetCauchy.lean:195) on the ball of radius `r := c₀ δ / W` in `v`, `c₀` fixed by
`κ`, the theta coefficients and `mixedRetainedLatticeBound S ν`. (ii) On that ball the shifted point
`((smallSlotShift g ν v.1 y.1, y.2), fastCoefficientPoint Y y.2 + v.2)` lies in `smallJointWideRoom … false p`:
`smallSlotShift` moves the slots by a factor `1 + O(r)` (the `thetaOrdinary` slots by `v_c · leadInverse_c`), leaves the
inverse slot fixed, so `h` moves by a relative `O(r)` (the two corrections stay in `[3/4, 5/4]`, `κ.slot_small`) and
`c` by at most `‖c‖ O(r) ≤ δ / (2 · latticeBound)`; hence the shifted `c` is `δ/2`-separated (admissible), the sector,
the radius `‖h‖ < mixedRetainedRadius S` and the slope budget `4 (M_p + σ) ‖h‖ < D` hold with margin, and the coefficient
point stays in the `64 β` room (`κ.coefficient_cover` gives the `128 β` room, margin `G.amplitude/(64 β)`).
Analyticity in `v` there: `smallBaseValueAt_analyticOnNhd_joint` composed with `smallValue_shiftPoint_analyticAt`
(SmallValueAnalytic.lean:1898,1922). (iii) The base value at the shifted point: the free term is bounded on the
coefficient box; the clock prefactors by `(1 + 2 A₀)^(l+s) (1 + 2/A₁)^s`; the cut retained sum by
`Cret · ∑' i, mixedSmallActualMajorant G ν i` with `Cret := max 1 (mixedRetainedComponentPrefactor S ν δ'' /
mixedSmallComponentPrefactor S ν)`, `δ'' := (δ/2) ‖h'‖ / D ≥ δ / (8 W D)`, exactly as in the proof of
`smallRetainedSum_summable` (SmallTransition/RetainedSummable.lean:463, its private chain: copy what is needed);
`mixedRetainedComponentPrefactor S ν δ''` is a fixed polynomial in `max 1 δ''⁻¹`
(RetainedMeromorphicDefs.lean:31–42). Collect the powers of `W` and `δ⁻¹` into `N₀` (chosen after the word).
The retained sum bound is `smallBin_retainedSum_norm_le` (SmallRetainedBound.lean). -/
theorem smallValue_false_frozen_bound {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ (M₀ : ℝ) (N₀ : ℕ), 0 ≤ M₀ ∧ ∀ (p : ℤ) (W δ : ℝ), 1 ≤ W → 0 < δ → δ ≤ 1 →
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
        y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
        (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
        y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 →
        ‖smallInverseRatio g (fastExtension D) y‖ ≤ 2 * smallPoleInverseRadius S ν →
        -‖smallInverseRatio g (fastExtension D) y‖ / 3 ≤ (smallInverseRatio g (fastExtension D) y).re →
        8 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) *
            ‖smallInverseRatio g (fastExtension D) y‖ ≤ (mixedRateDenominator S : ℝ) →
        ‖(fastPoleRatio g (fastExtension D)).value y‖ ≤ W →
        (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value y) δ →
        ‖smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p y‖ ≤ M₀ * W ^ N₀ * δ⁻¹ ^ N₀ := by
  classical
  obtain ⟨B₀, N, hB₀, hbase⟩ := smallBin_falseBase_le g G I κ ν hν
  obtain ⟨Ks, hKs, hshift⟩ := smallBin_slotShift_sub_le g ν
  obtain ⟨K₀, hK₀, hjet⟩ := norm_mixedOutputJet_le C word
  set Mf : ℝ := (mixedRetainedLatticeBound S ν : ℝ) + 1 with hMf
  have hMf1 : (1 : ℝ) ≤ Mf := by
    have : (0 : ℝ) ≤ mixedRetainedLatticeBound S ν := Nat.cast_nonneg _
    linarith
  have hMf0 : 0 < Mf := lt_of_lt_of_le one_pos hMf1
  set β := mixedContourBase (mixedRoomData S) with hβdef
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  set mg : ℝ := min G.amplitude (min G.inputRadius G.parameterRadius) / (64 * β) with hmg
  have hmg0 : 0 < mg := by
    have := G.amplitude_positive
    have := G.input_positive
    have := G.parameter_positive
    exact div_pos (lt_min (by assumption) (lt_min (by assumption) (by assumption))) (by positivity)
  set c₀ : ℝ := min mg (1 / (96 * (Ks + 1) * Mf)) with hc₀
  have hc₀pos : 0 < c₀ := lt_min hmg0 (by positivity)
  have hc₀mg : c₀ ≤ mg := min_le_left _ _
  have hc₀K : c₀ ≤ 1 / (96 * (Ks + 1) * Mf) := min_le_right _ _
  have hc₀1 : c₀ ≤ 1 := hc₀K.trans (by
    rw [div_le_one (by positivity)]
    nlinarith)
  have hKsc₀ : Ks * c₀ ≤ 1 / (96 * Mf) := by
    calc Ks * c₀ ≤ (Ks + 1) * (1 / (96 * (Ks + 1) * Mf)) :=
          mul_le_mul (by linarith) hc₀K hc₀pos.le (by linarith)
      _ = 1 / (96 * Mf) := by field_simp
  have hKsc₀' : Ks * c₀ ≤ 1 / 96 := hKsc₀.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith)
  set Dq : ℝ := (mixedRateDenominator S : ℝ) with hDq
  have hD1 : (1 : ℝ) ≤ Dq := by
    rw [hDq]
    exact Nat.one_le_cast.mpr I.costs.denominator_positive
  refine ⟨K₀ * B₀ * (4 * Dq) ^ N * c₀⁻¹ ^ word.length, N + word.length, by positivity, ?_⟩
  intro p W δ hW hδ hδ1 y hball hslots hinv hhR hsec hbud hCW hsep
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW
  have hslot := κ.slot_pos
  obtain ⟨hsPIR0, hsPIReq⟩ := smallBinF_poleInverseRadius_bounds S ν
  have hσ0 : (0 : ℝ) ≤ mixedSmallSlopeShift S ν := Nat.cast_nonneg _
  set h : ℂ := smallInverseRatio g (fastExtension D) y with hhdef
  set c : ℂ := (fastPoleRatio g (fastExtension D)).value y with hcdef
  have hch : c = h⁻¹ := smallBinS_value_eq_inv g (fastExtension D) y
  -- the ordinary data
  have hball2 : y.2 ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.closedBall_subset_ball (by nlinarith [κ.radius_pos]) hball
  have hball2c : y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := Metric.ball_subset_closedBall hball2
  have hball4 : y.2 ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hball2
  have hord : y.2 ∈ (fastChartData A).ordinaryDomain := κ.ball_inside hball4
  have hunitB := smallBinS_ratioUnit_ball g κ y.2 hball2c
  have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ := by
    have := κ.cutoff_pos
    linarith [hunitB.2.2]
  have hunit0 : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfloor
    linarith [κ.cutoff_pos]
  have hcoefPt : fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G :=
    κ.coefficient_cover y.2 hball2
  -- corrections at the centre
  have hθy : ∀ cc : Fin 2, ‖smallTheta g cc y.1‖ ≤ 3 / 16 := by
    intro cc
    have := smallBinS_theta_le g κ cc y.1 hslots
    have h2 : 3 / 2 * κ.slot / (8 * κ.slot) = 3 / 16 := by
      have := hslot.ne'
      field_simp
      ring
    rwa [h2] at this
  have hlow : ∀ s : ℂ, ‖s‖ ≤ 1 / 4 → 3 / 4 ≤ ‖(1 : ℂ) + s‖ := by
    intro s hs
    have := norm_sub_norm_le (1 : ℂ) (-s)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hne : ∀ s : ℂ, ‖s‖ ≤ 1 / 4 → (1 : ℂ) + s ≠ 0 := by
    intro s hs h0
    have := hlow s hs
    rw [h0, norm_zero] at this
    linarith
  have hhne : h ≠ 0 := by
    rw [hhdef, smallBinS_inverseRatio_eq g (fastExtension D) y]
    exact div_ne_zero (mul_ne_zero hinv (hne _ ((hθy 1).trans (by norm_num))))
      (mul_ne_zero hunit0 (hne _ ((hθy 0).trans (by norm_num))))
  have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hhne
  have hcn : ‖c‖ = ‖h‖⁻¹ := by rw [hch, norm_inv]
  have hhW : W⁻¹ ≤ ‖h‖ := by
    have : ‖h‖⁻¹ ≤ W := hcn ▸ hCW
    rw [inv_le_comm₀ hW0 hhpos]
    exact this
  -- the polydisc radius
  set r : ℝ := c₀ * δ / W with hr
  have hrpos : 0 < r := by positivity
  have hrc₀ : r ≤ c₀ := by
    rw [hr, mul_div_assoc]
    exact mul_le_of_le_one_right hc₀pos.le ((div_le_one hW0).mpr (hδ1.trans hW))
  have hr1 : r ≤ 1 := hrc₀.trans hc₀1
  have hrW : r * W = c₀ * δ := by rw [hr]; field_simp
  -- the shifted points
  have hpt : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) r,
      ((smallSlotShift g ν v.1 y.1, y.2), fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈
          smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p ∧
        (smallPoleLattices S ν).Separated
          ((fastPoleRatio g (fastExtension D)).value (smallSlotShift g ν v.1 y.1, y.2)) (δ / 2) ∧
        W⁻¹ / 2 ≤ ‖smallInverseRatio g (fastExtension D) (smallSlotShift g ν v.1 y.1, y.2)‖ := by
    intro v hv
    have hvn : ‖v‖ < r := by simpa using hv
    have hv1 : ‖v.1‖ ≤ r := (norm_fst_le v).trans hvn.le
    have hv2 : ‖v.2‖ < mg := lt_of_le_of_lt (norm_snd_le v) (lt_of_lt_of_le hvn (hrc₀.trans hc₀mg))
    set z' := smallSlotShift g ν v.1 y.1 with hz'
    have hdz : ∀ t, ‖z' t - y.1 t‖ ≤ Ks * r * (3 / 2 * κ.slot) :=
      hshift r (3 / 2 * κ.slot) hrpos.le hr1 (by positivity) v.1 y.1 hv1 hslots
    have hKsr : Ks * r ≤ 1 / 96 := (mul_le_mul_of_nonneg_left hrc₀ hKs).trans hKsc₀'
    have hslz : ∀ t, ‖z' t‖ ≤ 7 / 4 * κ.slot := by
      intro t
      have h1 : ‖z' t‖ ≤ ‖y.1 t‖ + ‖z' t - y.1 t‖ := by
        have := norm_add_le (y.1 t) (z' t - y.1 t)
        rwa [add_sub_cancel] at this
      have h2 : Ks * r * (3 / 2 * κ.slot) ≤ 1 / 96 * (3 / 2 * κ.slot) :=
        mul_le_mul_of_nonneg_right hKsr (by positivity)
      linarith [hslots t, hdz t]
    have hslz2 : ∀ t, ‖z' t‖ ≤ 2 * κ.slot := fun t => (hslz t).trans (by linarith)
    have hθz : ∀ cc : Fin 2, ‖smallTheta g cc z'‖ ≤ 1 / 4 := by
      intro cc
      have := smallBinS_theta_le g κ cc z' hslz2
      have h2 : 2 * κ.slot / (8 * κ.slot) = 1 / 4 := by
        have := hslot.ne'
        field_simp
        ring
      rwa [h2] at this
    set η : ℝ := Ks * r * (3 / 2 * κ.slot) / (8 * κ.slot) with hη
    have hη0 : 0 ≤ η := by positivity
    have hηeq : η = 3 / 16 * (Ks * r) := by rw [hη]; field_simp; ring
    have hη1 : η ≤ 1 / 512 := by rw [hηeq]; nlinarith
    have hθd : ∀ cc : Fin 2, ‖smallTheta g cc z' - smallTheta g cc y.1‖ ≤ η :=
      fun cc => smallBinS_theta_sub_le g κ cc z' y.1 hdz
    have hinvz : z' (fastPoleRatio g (fastExtension D)).inverseSlot =
        y.1 (fastPoleRatio g (fastExtension D)).inverseSlot :=
      smallBinS_slotShift_inverse g (fastExtension D) ν v.1 y.1
    set h' : ℂ := smallInverseRatio g (fastExtension D) (z', y.2) with hh'def
    have hpert : ‖h' - h‖ ≤ 16 * η * ‖h‖ := by
      rw [hh'def, hhdef, smallBinS_inverseRatio_eq g (fastExtension D) (z', y.2),
        smallBinS_inverseRatio_eq g (fastExtension D) y]
      simp only []
      rw [hinvz]
      refine smallBinS_quotient_perturb hη0 (hη1.trans (by norm_num)) (by rw [sub_self, norm_zero]; positivity)
        (by rw [sub_self, norm_zero]; positivity) ?_ ?_ ?_ ?_ hunit0
      · rw [add_sub_add_left_eq_sub]; exact hθd 1
      · rw [add_sub_add_left_eq_sub]; exact hθd 0
      · exact (by norm_num : (1 : ℝ) / 2 ≤ 3 / 4).trans (hlow _ ((hθy 1).trans (by norm_num)))
      · exact (by norm_num : (1 : ℝ) / 2 ≤ 3 / 4).trans (hlow _ ((hθy 0).trans (by norm_num)))
    have h16 : 16 * η ≤ 1 / 32 := by linarith
    have hpert' : ‖h' - h‖ ≤ ‖h‖ / 32 := by nlinarith
    have hh'lo : 31 / 32 * ‖h‖ ≤ ‖h'‖ := by
      have := norm_sub_norm_le h h'
      rw [norm_sub_rev] at this
      linarith
    have hh'hi : ‖h'‖ ≤ 33 / 32 * ‖h‖ := by
      have := norm_sub_norm_le h' h
      linarith
    have hh'pos : 0 < ‖h'‖ := lt_of_lt_of_le (by positivity) hh'lo
    have hh'ne : h' ≠ 0 := norm_pos_iff.mp hh'pos
    have hc'h : (fastPoleRatio g (fastExtension D)).value (z', y.2) = h'⁻¹ :=
      smallBinS_value_eq_inv g (fastExtension D) (z', y.2)
    have hdC : ‖h'⁻¹ - h⁻¹‖ ≤ δ / (2 * Mf) := by
      have heq : h'⁻¹ - h⁻¹ = (h - h') / (h' * h) := by field_simp
      rw [heq, norm_div, norm_mul, norm_sub_rev]
      rw [div_le_iff₀ (by positivity)]
      calc ‖h' - h‖ ≤ 16 * η * ‖h‖ := hpert
        _ = 3 * (Ks * r) * ‖h‖ := by rw [hηeq]; ring
        _ ≤ δ / (2 * Mf) * (31 / 32 * W⁻¹) * ‖h‖ := by
            apply mul_le_mul_of_nonneg_right _ hhpos.le
            have hKr : Ks * r * W ≤ δ / (96 * Mf) := by
              calc Ks * r * W = Ks * c₀ * δ := by rw [mul_assoc, hrW]; ring
                _ ≤ 1 / (96 * Mf) * δ := mul_le_mul_of_nonneg_right hKsc₀ hδ.le
                _ = δ / (96 * Mf) := by ring
            have hKr' : Ks * r ≤ δ / (96 * Mf) / W := by rw [le_div_iff₀ hW0]; exact hKr
            have e1 : 3 * (δ / (96 * Mf) / W) = (δ / (Mf * W)) * (1 / 32) := by field_simp; ring
            have e2 : δ / (2 * Mf) * (31 / 32 * W⁻¹) = (δ / (Mf * W)) * (31 / 64) := by field_simp; ring
            have hq0 : 0 ≤ δ / (Mf * W) := by positivity
            calc 3 * (Ks * r) ≤ 3 * (δ / (96 * Mf) / W) := by linarith
              _ = (δ / (Mf * W)) * (1 / 32) := e1
              _ ≤ (δ / (Mf * W)) * (31 / 64) := by nlinarith
              _ = δ / (2 * Mf) * (31 / 32 * W⁻¹) := e2.symm
        _ ≤ δ / (2 * Mf) * ‖h'‖ * ‖h‖ := by
            apply mul_le_mul_of_nonneg_right _ hhpos.le
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith
        _ = δ / (2 * Mf) * (‖h'‖ * ‖h‖) := by ring
    have hsepz : (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value (z', y.2)) (δ / 2) := by
      intro i q
      have h0 := hsep i q
      rw [hch] at h0
      rw [hc'h]
      have hmul : ((smallPoleLattices S ν).multiple i) ≤ Mf := by
        show (i.val : ℝ) + 1 ≤ (mixedRetainedLatticeBound S ν : ℝ) + 1
        have : i.val < mixedRetainedLatticeBound S ν := i.isLt
        have : (i.val : ℝ) ≤ mixedRetainedLatticeBound S ν := by exact_mod_cast this.le
        linarith
      have hmul0 : 0 ≤ (smallPoleLattices S ν).multiple i := ((smallPoleLattices S ν).multiple_positive i).le
      set Lq : ℂ := (((smallPoleLattices S ν).offset i + (smallPoleLattices S ν).period i * q : ℝ) : ℂ)
      set mu : ℂ := ((smallPoleLattices S ν).multiple i : ℂ)
      have hdecomp : mu * h⁻¹ - Lq = (mu * h'⁻¹ - Lq) - mu * (h'⁻¹ - h⁻¹) := by ring
      have htri := norm_sub_le (mu * h'⁻¹ - Lq) (mu * (h'⁻¹ - h⁻¹))
      rw [← hdecomp] at htri
      have hmn : ‖mu * (h'⁻¹ - h⁻¹)‖ ≤ δ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmul0]
        calc (smallPoleLattices S ν).multiple i * ‖h'⁻¹ - h⁻¹‖ ≤ Mf * (δ / (2 * Mf)) :=
              mul_le_mul hmul hdC (norm_nonneg _) hMf0.le
          _ = δ / 2 := by field_simp
      linarith
    have hnum' : g.ratioUnit (fastExtension D) y.2 *
        (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * z' t) ≠ 0 := by
      have := smallBinS_numerator_eq g (fastExtension D) (z', y.2)
      simp only [] at this
      rw [this]
      exact mul_ne_zero hunit0 (hne _ (hθz 0))
    have hden' : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * z' t ≠ 0 := by
      have := smallBinS_denominator_eq g (fastExtension D) (z', y.2)
      simp only [] at this
      rw [this]
      exact hne _ (hθz 1)
    have hretR : ‖h'‖ < mixedRetainedRadius S := by
      rw [← hsPIReq]
      nlinarith
    have hsec' : -‖h'‖ / 2 < h'.re := by
      have hre : h.re - ‖h' - h‖ ≤ h'.re := by
        have h1 := Complex.abs_re_le_norm (h' - h)
        rw [Complex.sub_re] at h1
        have h2 := neg_abs_le (h'.re - h.re)
        linarith
      nlinarith
    have hbud' : 4 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * ‖h'‖ <
        (mixedRateDenominator S : ℝ) := by
      have hX : 0 ≤ ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) := by positivity
      have h1 : 4 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * ‖h'‖ ≤
          4 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * (33 / 32 * ‖h‖) :=
        mul_le_mul_of_nonneg_left hh'hi (by positivity)
      nlinarith
    refine ⟨⟨hord, smallBinS_coefficientRoom_add G hcoefPt hv2, fun t => lt_of_le_of_lt (hslz t) (by linarith),
      hnum', hden', fun _ => ⟨by show z' _ ≠ 0; rw [hinvz]; exact hinv, hretR, hsec', hbud', ⟨δ / 2, by positivity, hsepz⟩⟩,
      hfloor⟩, hsepz, ?_⟩
    have : W⁻¹ / 2 ≤ 31 / 32 * ‖h‖ := by nlinarith
    linarith
  -- the shifted value on the ball
  set f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ :=
    smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p y with hf
  have hfan : AnalyticOnNhd ℂ f (Metric.ball 0 r) := by
    intro v hv
    have hq := (hpt v hv).1
    have hΦ := smallBaseValueAt_analyticOnNhd_joint G g I κ (fastChartData A) ν false p _ hq
    have hψ := smallValue_shiftPoint_analyticAt g (fastChartData A) ν
      (q := (y, v)) (by simpa using hord)
    have hι : AnalyticAt ℂ (fun v' : (ℂ × ℂ) × MixedCoefficientPoint S => (y, v')) v :=
      analyticAt_const.prod analyticAt_id
    exact hΦ.comp_of_eq (hψ.comp_of_eq hι rfl) rfl
  set Mv : ℝ := B₀ * (4 * Dq * W / δ) ^ N with hMv
  have hfb : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) r, ‖f v‖ ≤ Mv := by
    intro v hv
    obtain ⟨hq, hsepv, hhv⟩ := hpt v hv
    have hb := hbase p _ (δ / 2) hq (by positivity) hsepv
    refine hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hB₀)
    set hv' := ‖smallInverseRatio g (fastExtension D) (smallSlotShift g ν v.1 y.1, y.2)‖
    have hhv0 : 0 < hv' := lt_of_lt_of_le (by positivity) hhv
    refine max_le ?_ ?_
    · rw [le_div_iff₀ hδ]
      have : 1 ≤ Dq * W := one_le_mul_of_one_le_of_one_le hD1 hW
      nlinarith
    · rw [inv_div, div_le_div_iff₀ (by positivity) hδ]
      have hWh : 1 ≤ 2 * W * hv' := by
        have h2 : 2 * W * (W⁻¹ / 2) = 1 := by field_simp
        have := mul_le_mul_of_nonneg_left hhv (by positivity : (0 : ℝ) ≤ 2 * W)
        linarith
      calc Dq * δ = Dq * δ * 1 := by ring
        _ ≤ Dq * δ * (2 * W * hv') := mul_le_mul_of_nonneg_left hWh (by positivity)
        _ = 4 * Dq * W * (δ / 2 * hv') := by ring
  have hJ := hjet f r Mv hrpos hfan hfb
  have hval : smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p y = mixedOutputJet C f word 0 := rfl
  rw [hval]
  refine hJ.trans (le_of_eq ?_)
  rw [hMv, hr]
  have hδ0 := hδ.ne'
  have hc0 := hc₀pos.ne'
  have hW0' := hW0.ne'
  simp only [inv_pow, div_pow, mul_pow, pow_add]
  field_simp

end Hilbert16.MixedLayers
