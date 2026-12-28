import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRetirementDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
/-!
# The retirement head is bounded independently of the bin
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A clock shift is bounded by the shift. -/
private theorem smallHead_clockShift_norm_le (v : ℂ × ℂ) (c : Fin 2) :
    ‖fastClockShift v c‖ ≤ ‖v‖ := by
  unfold fastClockShift
  split_ifs
  · exact norm_fst_le v
  · exact norm_snd_le v

/-- An exponential with exponent of modulus at most `log (9/8)` has modulus at most `9/8`. -/
private theorem smallHead_exp_norm_le (w : ℂ) (r : ℝ) (hw : ‖w‖ ≤ r) (hr : r ≤ Real.log (9 / 8)) :
    ‖Complex.exp w‖ ≤ 9 / 8 := by
  rw [Complex.norm_exp]
  calc Real.exp w.re ≤ Real.exp (Real.log (9 / 8)) :=
        Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans (hw.trans hr))
    _ = 9 / 8 := Real.exp_log (by norm_num)

/-- Multiplying a slot of modulus at most `7/4 s` by an exponential of modulus at most `9/8` gives at most `2 s`. -/
private theorem smallHead_mul_exp_le {x w : ℂ} {s : ℝ} (hs : 0 < s) (hx : ‖x‖ ≤ 7 / 4 * s)
    (hw : ‖Complex.exp w‖ ≤ 9 / 8) : ‖x * Complex.exp w‖ ≤ 2 * s := by
  rw [norm_mul]
  calc ‖x‖ * ‖Complex.exp w‖ ≤ (7 / 4 * s) * (9 / 8) :=
        mul_le_mul hx hw (norm_nonneg _) (by linarith)
    _ ≤ 2 * s := by linarith

/-- The slot shift keeps every small argument below `2 s` when the slots are below `7/4 s`. -/
private theorem smallHead_slotShift_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ν : ℝ) (s ρ : ℝ) (hs : 0 < s) (v : ℂ × ℂ) (hv : ‖v‖ ≤ ρ)
    (hρ : ρ ≤ 1 / 64)
    (hB : (‖(fastChargeWeight ν : ℂ)‖ + ‖(mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)‖ +
      ‖((smallOmega S : ℝ) : ℂ)‖) * ρ ≤ Real.log (9 / 8))
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * s)
    (t : Fin (Fintype.card (FastSlotIndex g))) :
    ‖smallSlotShift g ν v z t‖ ≤ 2 * s := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg v).trans hv
  have hc : ∀ c, ‖fastClockShift v c‖ ≤ ρ := fun c => (smallHead_clockShift_norm_le v c).trans hv
  have hzt : ‖z t‖ ≤ 7 / 4 * s := hz t
  have hnu : 0 ≤ ‖(fastChargeWeight ν : ℂ)‖ := norm_nonneg _
  have hsig : 0 ≤ ‖(mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)‖ := norm_nonneg _
  have hom : 0 ≤ ‖((smallOmega S : ℝ) : ℂ)‖ := norm_nonneg _
  -- exponent of the charge slot
  have hEC : ‖-(fastChargeWeight ν : ℂ) * fastClockShift v d +
      ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d)‖ ≤
      Real.log (9 / 8) := by
    have h1 : ‖-(fastChargeWeight ν : ℂ) * fastClockShift v d‖ ≤ ‖(fastChargeWeight ν : ℂ)‖ * ρ := by
      rw [neg_mul, norm_neg]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hc d) (norm_nonneg _))
    have h2 : ‖((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) *
        fastClockShift v (otherMixedClock d)‖ ≤ ‖(mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)‖ * ρ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _))
    have h3 := norm_add_le (-(fastChargeWeight ν : ℂ) * fastClockShift v d)
      (((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d))
    have h4 : ‖(fastChargeWeight ν : ℂ)‖ * ρ + ‖(mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)‖ * ρ ≤
        (‖(fastChargeWeight ν : ℂ)‖ + ‖(mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)‖ +
          ‖((smallOmega S : ℝ) : ℂ)‖) * ρ := by
      nlinarith [mul_nonneg hom hρ0]
    linarith [hB]
  -- exponent of the other slots
  have hEO : ‖-((smallOmega S : ℝ) : ℂ) * fastClockShift v (otherMixedClock d)‖ ≤ Real.log (9 / 8) := by
    rw [neg_mul, norm_neg]
    have h2 : ‖((smallOmega S : ℝ) : ℂ)‖ * ‖fastClockShift v (otherMixedClock d)‖ ≤
        ‖((smallOmega S : ℝ) : ℂ)‖ * ρ := mul_le_mul_of_nonneg_left (hc _) hom
    have h4 : ‖((smallOmega S : ℝ) : ℂ)‖ * ρ ≤
        (‖(fastChargeWeight ν : ℂ)‖ + ‖(mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)‖ +
          ‖((smallOmega S : ℝ) : ℂ)‖) * ρ := by
      nlinarith [mul_nonneg hnu hρ0, mul_nonneg hsig hρ0]
    have h5 := norm_mul_le ((smallOmega S : ℝ) : ℂ) (fastClockShift v (otherMixedClock d))
    linarith [hB]
  have hexpC : ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d +
      ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d))‖ ≤
      9 / 8 := smallHead_exp_norm_le _ _ hEC le_rfl
  have hexpO : ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v (otherMixedClock d))‖ ≤ 9 / 8 :=
    smallHead_exp_norm_le _ _ hEO le_rfl
  obtain ⟨k, hk⟩ : ∃ k, ((fastSlotEquiv g).symm t).1 = k := ⟨_, rfl⟩
  unfold smallSlotShift fastSlotShift
  simp only [hk]
  cases k with
  | charge => exact smallHead_mul_exp_le hs hzt hexpC
  | shift => exact smallHead_mul_exp_le hs hzt hexpO
  | shiftNode l => exact smallHead_mul_exp_le hs hzt hexpO
  | shiftOrdinary =>
      try dsimp only
      have hshz : ‖fastSlotAt g z .shift trivial‖ ≤ 7 / 4 * s := by
        unfold fastSlotAt
        exact hz _
      have hsum : ‖z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖ ≤
          7 / 4 * s * (1 + ρ) := by
        calc _ ≤ ‖z t‖ + ‖fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖ :=
              norm_add_le _ _
          _ ≤ 7 / 4 * s + ρ * (7 / 4 * s) :=
              add_le_add hzt ((norm_mul_le _ _).trans
                (mul_le_mul (hc _) hshz (norm_nonneg _) hρ0))
          _ = 7 / 4 * s * (1 + ρ) := by ring
      have hsρ : s * ρ ≤ s * (1 / 64) := mul_le_mul_of_nonneg_left hρ hs.le
      have hfin : 7 / 4 * s * (1 + ρ) * (9 / 8) ≤ 2 * s := by nlinarith
      rw [norm_mul]
      calc ‖z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖ *
            ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v (otherMixedClock d))‖
          ≤ (7 / 4 * s * (1 + ρ)) * (9 / 8) :=
            mul_le_mul hsum hexpO (norm_nonneg _) (by nlinarith)
        _ ≤ 2 * s := hfin
  | inverse => exact hzt.trans (by linarith)
  | thetaNode c l => exact hzt.trans (by linarith)
  | thetaOrdinary c =>
      try dsimp only
      have hlz : ‖fastSlotAt g z (.leadInverse c) trivial‖ ≤ 7 / 4 * s := by
        unfold fastSlotAt
        exact hz _
      have hsum : ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial‖ ≤
          7 / 4 * s * (1 + ρ) := by
        calc _ ≤ ‖z t‖ + ‖fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial‖ :=
              norm_add_le _ _
          _ ≤ 7 / 4 * s + ρ * (7 / 4 * s) :=
              add_le_add hzt ((norm_mul_le _ _).trans
                (mul_le_mul (hc _) hlz (norm_nonneg _) hρ0))
          _ = 7 / 4 * s * (1 + ρ) := by ring
      have hsρ : s * ρ ≤ s * (1 / 64) := mul_le_mul_of_nonneg_left hρ hs.le
      nlinarith
  | leadInverse c => exact hzt.trans (by linarith)

/-- The correction sum of a clock at slots bounded by `r` is at most `r` times the total correction modulus. -/
private theorem smallHead_theta_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (r : ℝ) (hz : ∀ t, ‖z t‖ ≤ r) :
    ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ ≤
      r * ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
  have hc : ∀ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤
      ‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖ := by
    intro s
    fin_cases c
    · simp only [Fin.zero_eta]
      linarith [norm_nonneg (fastThetaCoeff g 1 s.1)]
    · simp only [Fin.mk_one]
      linarith [norm_nonneg (fastThetaCoeff g 0 s.1)]
  have hsum : ∑ t, (‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
      ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖) =
      ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) :=
    Equiv.sum_comp (fastSlotEquiv g).symm
      (fun s : FastSlotIndex g => ‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)
  calc ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖
      ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ := norm_sum_le _ _
    _ ≤ ∑ t, (‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
          ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖) * r := by
        apply Finset.sum_le_sum
        intro t _
        rw [norm_mul]
        exact mul_le_mul (hc _) (hz t) (norm_nonneg _) (by positivity)
    _ = r * ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
        rw [← Finset.sum_mul, hsum]
        ring

/-- A shift of norm at most `ρ` keeps a point of the `128 β` coefficient room in the `64 β` room, when `ρ` is at
most the margin of the two rooms. -/
private theorem smallHead_coeff_shift_mem (G : MixedTreeCoefficients S) (β : ℝ) (hβ : 0 < β)
    (ρ : ℝ) (pt w : MixedCoefficientPoint S) (hpt : pt ∈ mixedSmallCoefficientRoom G (128 * β))
    (hw : ‖w‖ ≤ ρ) (hA : ρ ≤ 2 * G.amplitude / (128 * β)) (hI : ρ ≤ 2 * G.inputRadius / (128 * β))
    (hP : ρ ≤ 2 * G.parameterRadius / (128 * β)) :
    pt + w ∈ mixedSmallCoefficientRoom G (64 * β) := by
  have eA : 2 * G.amplitude / (64 * β) = 2 * (2 * G.amplitude / (128 * β)) := by
    field_simp
    ring
  have eI : 2 * G.inputRadius / (64 * β) = 2 * (2 * G.inputRadius / (128 * β)) := by
    field_simp
    ring
  have eP : 2 * G.parameterRadius / (64 * β) = 2 * (2 * G.parameterRadius / (128 * β)) := by
    field_simp
    ring
  simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_setOf_eq] at hpt ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hpt
  have w1 : ‖w.1‖ ≤ ρ := (norm_fst_le w).trans hw
  have w21 : ‖w.2.1‖ ≤ ρ := ((norm_fst_le w.2).trans (norm_snd_le w)).trans hw
  have w221 : ‖w.2.2.1‖ ≤ ρ := ((norm_fst_le w.2.2).trans ((norm_snd_le w.2).trans (norm_snd_le w))).trans hw
  have w222 : ‖w.2.2.2‖ ≤ ρ := ((norm_snd_le w.2.2).trans ((norm_snd_le w.2).trans (norm_snd_le w))).trans hw
  simp only [Prod.fst_add, Prod.snd_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eA]
    calc ‖pt.1 + w.1‖ ≤ ‖pt.1‖ + ‖w.1‖ := norm_add_le _ _
      _ < 2 * G.amplitude / (128 * β) + ρ := add_lt_add_of_lt_of_le h1 w1
      _ ≤ 2 * (2 * G.amplitude / (128 * β)) := by linarith
  · rw [eA]
    calc ‖pt.2.1 + w.2.1‖ ≤ ‖pt.2.1‖ + ‖w.2.1‖ := norm_add_le _ _
      _ < 2 * G.amplitude / (128 * β) + ρ := add_lt_add_of_lt_of_le h2 w21
      _ ≤ 2 * (2 * G.amplitude / (128 * β)) := by linarith
  · rw [eI]
    have hsplit : pt.2.2.1 + w.2.2.1 - (S.stateCenter : ℂ) =
        (pt.2.2.1 - (S.stateCenter : ℂ)) + w.2.2.1 := by ring
    rw [hsplit]
    calc ‖(pt.2.2.1 - (S.stateCenter : ℂ)) + w.2.2.1‖ ≤
          ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ + ‖w.2.2.1‖ := norm_add_le _ _
      _ < 2 * G.inputRadius / (128 * β) + ρ := add_lt_add_of_lt_of_le h3 (w221)
      _ ≤ 2 * (2 * G.inputRadius / (128 * β)) := by linarith
  · rw [eP]
    have hsplit : pt.2.2.2 + w.2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + w.2.2.2 := by ring
    rw [hsplit]
    calc ‖(pt.2.2.2 - complexify S.parameterCenter) + w.2.2.2‖ ≤
          ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖w.2.2.2‖ := norm_add_le _ _
      _ < 2 * G.parameterRadius / (128 * β) + ρ := add_lt_add_of_lt_of_le h4 w222
      _ ≤ 2 * (2 * G.parameterRadius / (128 * β)) := by linarith

/-- The polynomial of degree at most `J` in the inverse ratio is bounded by the damping coefficient bounds times
powers of the bound `H` of the inverse ratio, with a sum up to `N ≥ J`. -/
private theorem smallHead_fullPoly_norm_le (S : MixedSpec) (ν : ℝ) (l J N : ℕ) (hJ : J ≤ N)
    (h : ℂ) (H : ℝ) (hH : 0 ≤ H) (hh : ‖h‖ ≤ H) (w2 : ℂ × MixedCoefficientPoint S) (B : ℕ → ℝ)
    (hB0 : ∀ q, 0 ≤ B q)
    (hB : ∀ q, q ≤ N → ‖mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) w2‖ ≤ B q) :
    ‖mixedSmallFullPolynomial S ν l J (h, w2)‖ ≤ ∑ q ∈ Finset.range (N + 1), B q * H ^ q := by
  unfold mixedSmallFullPolynomial
  calc ‖∑ q ∈ Finset.range (J + 1), mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) w2 * h ^ q‖
      ≤ ∑ q ∈ Finset.range (J + 1), ‖mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) w2 * h ^ q‖ :=
        norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.range (J + 1), B q * H ^ q := by
        apply Finset.sum_le_sum
        intro q hq
        have hqJ : q ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        rw [norm_mul, norm_pow]
        exact mul_le_mul (hB q (hqJ.trans hJ)) (pow_le_pow_left₀ (norm_nonneg _) hh q)
          (by positivity) (hB0 q)
    _ ≤ ∑ q ∈ Finset.range (N + 1), B q * H ^ q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_subset_range.mpr (Nat.succ_le_succ hJ)
        · intro q _ _
          exact mul_nonneg (hB0 q) (pow_nonneg hH q)

/-- A complex number of modulus at most `1/4` has `1 + w` of modulus between `3/4` and `5/4`. -/
private theorem smallHead_one_add_norm (w : ℂ) (hw : ‖w‖ ≤ 1 / 4) :
    3 / 4 ≤ ‖1 + w‖ ∧ ‖1 + w‖ ≤ 5 / 4 := by
  have h1 := norm_sub_le (1 + w) w
  rw [add_sub_cancel_right, norm_one] at h1
  have h2 := norm_add_le (1 : ℂ) w
  rw [norm_one] at h2
  constructor <;> linarith

/-- The inverse ratio of a slot vector of modulus at most `2 s` is bounded by `1 / c` when the ratio unit exceeds
`2048 c`. -/
private theorem smallHead_inverseRatio_bound {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (s c : ℝ)
    (hs : 0 < s) (hs16 : s ≤ 1 / 16) (hc : 0 < c)
    (hT : s * ∑ s' : FastSlotIndex g, (‖fastThetaCoeff g 0 s'.1‖ + ‖fastThetaCoeff g 1 s'.1‖) ≤ 1 / 8)
    (hz : ∀ t, ‖y.1 t‖ ≤ 2 * s) (hu : 2048 * c < ‖g.ratioUnit E y.2‖) :
    3 / 4 ≤ ‖1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t‖ ∧
      ‖smallInverseRatio g E y‖ ≤ 1 / c := by
  have hX : ‖∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t‖ ≤ 1 / 4 :=
    (smallHead_theta_norm_le g d y.1 (2 * s) hz).trans (by linarith)
  have hY : ‖∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t‖ ≤ 1 / 4 :=
    (smallHead_theta_norm_le g (otherMixedClock d) y.1 (2 * s) hz).trans (by linarith)
  obtain ⟨hN34, _⟩ := smallHead_one_add_norm _ hX
  obtain ⟨_, hD54⟩ := smallHead_one_add_norm _ hY
  refine ⟨hN34, ?_⟩
  have hden : 2048 * c * (3 / 4) ≤ ‖(fastPoleRatio g E).unit y.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t)‖ := by
    rw [norm_mul]
    exact mul_le_mul hu.le hN34 (by norm_num) (norm_nonneg _)
  have hnum : ‖y.1 (fastPoleRatio g E).inverseSlot *
      (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t)‖ ≤ 2 * s * (5 / 4) := by
    rw [norm_mul]
    exact mul_le_mul (hz _) hD54 (norm_nonneg _) (by linarith)
  unfold smallInverseRatio
  rw [norm_div, div_le_iff₀ (by linarith)]
  calc ‖y.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t)‖
      ≤ 2 * s * (5 / 4) := hnum
    _ ≤ 1536 := by linarith
    _ = 1 / c * (2048 * c * (3 / 4)) := by field_simp; ring
    _ ≤ 1 / c * ‖(fastPoleRatio g E).unit y.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t)‖ :=
        mul_le_mul_of_nonneg_left hden (by positivity)

/-- The clock-power prefactor of a slot vector of modulus at most `2 s` is bounded by a constant of the geometry
and the inverse shift. -/
private theorem smallHead_clockPrefactor_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ν : ℝ) (l : ℕ) (s : ℝ) (hs : 0 < s) (hs16 : s ≤ 1 / 16)
    (hT : s * ∑ s' : FastSlotIndex g, (‖fastThetaCoeff g 0 s'.1‖ + ‖fastThetaCoeff g 1 s'.1‖) ≤ 1 / 8)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ 2 * s) :
    ‖smallClockPrefactor g ν l z‖ ≤
      (g.leadingCoeff d * (5 / 4)) ^ (l + mixedSmallInverseShift S ν) *
        ((g.leadingCoeff (otherMixedClock d) * (3 / 4))⁻¹) ^ mixedSmallInverseShift S ν := by
  have hld : 0 < g.leadingCoeff d := g.leading_pos d
  have hlo : 0 < g.leadingCoeff (otherMixedClock d) := g.leading_pos _
  have hθd : ‖smallTheta g d z‖ ≤ 1 / 4 :=
    (smallHead_theta_norm_le g d z (2 * s) hz).trans (by linarith)
  have hθo : ‖smallTheta g (otherMixedClock d) z‖ ≤ 1 / 4 :=
    (smallHead_theta_norm_le g (otherMixedClock d) z (2 * s) hz).trans (by linarith)
  have hleadd : ‖fastSlotAt g z (.leadInverse d) trivial‖ ≤ 1 := by
    unfold fastSlotAt
    exact (hz _).trans (by linarith)
  have hleado : ‖fastSlotAt g z (.leadInverse (otherMixedClock d)) trivial‖ ≤ 1 := by
    unfold fastSlotAt
    exact (hz _).trans (by linarith)
  obtain ⟨_, hd54⟩ := smallHead_one_add_norm _ hθd
  obtain ⟨ho34, _⟩ := smallHead_one_add_norm _ hθo
  have hA : ‖(g.leadingCoeff d : ℂ) * (1 + smallTheta g d z)‖ ≤ g.leadingCoeff d * (5 / 4) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hld.le]
    exact mul_le_mul_of_nonneg_left hd54 hld.le
  have hW : ‖((g.leadingCoeff (otherMixedClock d) : ℂ) * (1 + smallTheta g (otherMixedClock d) z))⁻¹‖ ≤
      (g.leadingCoeff (otherMixedClock d) * (3 / 4))⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlo.le]
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_left ho34 hlo.le
  unfold smallClockPrefactor
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have hWz : ‖((g.leadingCoeff (otherMixedClock d) : ℂ) * (1 + smallTheta g (otherMixedClock d) z))⁻¹ *
      fastSlotAt g z (.leadInverse (otherMixedClock d)) trivial‖ ≤
      (g.leadingCoeff (otherMixedClock d) * (3 / 4))⁻¹ := by
    rw [norm_mul]
    calc _ ≤ (g.leadingCoeff (otherMixedClock d) * (3 / 4))⁻¹ * 1 :=
          mul_le_mul hW hleado (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  calc ‖(g.leadingCoeff d : ℂ) * (1 + smallTheta g d z)‖ ^ (l + mixedSmallInverseShift S ν) *
        ‖fastSlotAt g z (.leadInverse d) trivial‖ ^ (smallLeadPower S ν - (l + mixedSmallInverseShift S ν)) *
        ‖((g.leadingCoeff (otherMixedClock d) : ℂ) * (1 + smallTheta g (otherMixedClock d) z))⁻¹ *
          fastSlotAt g z (.leadInverse (otherMixedClock d)) trivial‖ ^ mixedSmallInverseShift S ν
      ≤ (g.leadingCoeff d * (5 / 4)) ^ (l + mixedSmallInverseShift S ν) * 1 *
          ((g.leadingCoeff (otherMixedClock d) * (3 / 4))⁻¹) ^ mixedSmallInverseShift S ν := by
        apply mul_le_mul
        · apply mul_le_mul
          · exact pow_le_pow_left₀ (norm_nonneg _) hA _
          · exact pow_le_one₀ (norm_nonneg _) hleadd
          · exact pow_nonneg (norm_nonneg _) _
          · exact pow_nonneg (by linarith) _
        · exact pow_le_pow_left₀ (norm_nonneg _) hWz _
        · exact pow_nonneg (norm_nonneg _) _
        · exact mul_nonneg (pow_nonneg (by linarith) _) zero_le_one
    _ = _ := by ring

/-- A finite sum of analytic functions is analytic. -/
private theorem smallHead_analyticAt_finset_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*}
    (s : Finset ι) (f : ι → V → ℂ) {x : V} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun v => ∑ i ∈ s, f i v) x := by
  have h := Finset.analyticAt_sum s (c := x) (f := f) hf
  convert h using 1
  funext v
  simp [Finset.sum_apply]

/-- A constant times a finite sum of analytic functions, with a constant added, is analytic. -/
private theorem smallHead_analyticAt_one_add_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (f : ι → V → ℂ) {x : V} (hf : ∀ i, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun w => 1 + ∑ i, c i * f i w) x :=
  (analyticAt_const (v := (1 : ℂ))).add
    (smallHead_analyticAt_finset_sum Finset.univ (fun i w => c i * f i w)
      (fun i _ => (analyticAt_const (v := c i)).mul (hf i)))

/-- A finite sum of constants times analytic functions is analytic. -/
private theorem smallHead_analyticAt_sum_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (f : ι → V → ℂ) {x : V} (hf : ∀ i, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun w => ∑ i, c i * f i w) x :=
  smallHead_analyticAt_finset_sum Finset.univ (fun i w => c i * f i w)
    (fun i _ => (analyticAt_const (v := c i)).mul (hf i))

/-- The stage-true base value on the charge set, unfolded. -/
private theorem smallHead_trueBase_eq_of_mem {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (ν : ℝ) (J : ℕ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S)
    (hch : ν ∈ smallChargeSet S) :
    smallTrueBaseAt g E ν J z pt = smallFreeTerm S ν (fastSlotAt g z.1 .shift trivial) pt +
      smallChargeFactor g ν z.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l z.1 *
          mixedSmallFullPolynomial S ν l J (smallInverseRatio g E z, (fastSlotAt g z.1 .shift trivial, pt)) := by
  unfold smallTrueBaseAt
  rw [if_pos hch]

/-- The stage-true base value off the charge set vanishes. -/
private theorem smallHead_trueBase_eq_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (ν : ℝ) (J : ℕ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S)
    (hch : ν ∉ smallChargeSet S) : smallTrueBaseAt g E ν J z pt = 0 := by
  unfold smallTrueBaseAt
  rw [if_neg hch]

/-- A coordinate of an analytic vector-valued map is analytic. -/
private theorem smallHead_coord_analyticAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {N : ℕ}
    {zf : V → Fin N → ℂ} {v : V} (hz : AnalyticAt ℂ zf v) (t : Fin N) :
    AnalyticAt ℂ (fun w => zf w t) v :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) t).analyticAt _).comp hz

/-- The inverse ratio is analytic where its denominator does not vanish. -/
private theorem smallHead_inverse_analyticAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    (E : FlagChartExtension D) (y2 : ComplexSpace n)
    (zf : V → Fin (Fintype.card (FastSlotIndex g)) → ℂ) {v : V} (hz : AnalyticAt ℂ zf v)
    (hunit : g.ratioUnit E y2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y2 * zf v t) ≠ 0) :
    AnalyticAt ℂ (fun w => smallInverseRatio g E (zf w, y2)) v := by
  have hc : ∀ t, AnalyticAt ℂ (fun w => zf w t) v := fun t => smallHead_coord_analyticAt hz t
  have hNum := smallHead_analyticAt_one_add_sum (fun t => (fastPoleRatio g E).numerator t y2)
    (fun t w => zf w t) hc
  have hDen := smallHead_analyticAt_one_add_sum (fun t => (fastPoleRatio g E).denominator t y2)
    (fun t w => zf w t) hc
  unfold smallInverseRatio
  exact ((hc (fastPoleRatio g E).inverseSlot).mul hDen).div
    ((analyticAt_const (v := (fastPoleRatio g E).unit y2)).mul hNum) hunit

/-- The clock-power prefactor is analytic where the clock-`0` correction of the other clock keeps `1 + θ ≠ 0`. -/
private theorem smallHead_prefactor_analyticAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (l : ℕ)
    (zf : V → Fin (Fintype.card (FastSlotIndex g)) → ℂ) {v : V} (hz : AnalyticAt ℂ zf v)
    (hθo : (g.leadingCoeff (otherMixedClock 0) : ℂ) *
      (1 + smallTheta g (otherMixedClock 0) (zf v)) ≠ 0) :
    AnalyticAt ℂ (fun w => smallClockPrefactor g ν l (zf w)) v := by
  have hc : ∀ t, AnalyticAt ℂ (fun w => zf w t) v := fun t => smallHead_coord_analyticAt hz t
  have hθd : AnalyticAt ℂ (fun w => smallTheta g 0 (zf w)) v :=
    smallHead_analyticAt_sum_const (fun t => fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1)
      (fun t w => zf w t) hc
  have hθo' : AnalyticAt ℂ (fun w => smallTheta g (otherMixedClock 0) (zf w)) v :=
    smallHead_analyticAt_sum_const (fun t => fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1)
      (fun t w => zf w t) hc
  unfold smallClockPrefactor
  exact (((analyticAt_const.mul (analyticAt_const.add hθd)).pow _).mul
      ((hc (fastSlotEquiv g ⟨.leadInverse 0, trivial⟩)).pow _)).mul
    ((((analyticAt_const.mul (analyticAt_const.add hθo')).inv hθo).mul
      (hc (fastSlotEquiv g ⟨.leadInverse (otherMixedClock 0), trivial⟩))).pow _)

/-- The stage-true polynomial term of a fixed clock power is analytic at a shift `v` where the inverse ratio is analytic,
the shift slot is below `1/2` and the shifted coefficient point lies in the damping coefficient room. -/
private theorem smallHead_polyTerm_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (ν : ℝ) (hν : 0 ≤ ν) (J l : ℕ) (y2 : ComplexSpace n)
    (zf : (ℂ × ℂ) × MixedCoefficientPoint S → Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    {v : (ℂ × ℂ) × MixedCoefficientPoint S} (hz : AnalyticAt ℂ zf v)
    (hinv : AnalyticAt ℂ (fun w => smallInverseRatio g E (zf w, y2)) v)
    (hD : ‖zf v (fastSlotEquiv g ⟨.shift, trivial⟩)‖ < 1 / 2)
    (hpt : fastCoefficientPoint Y y2 + v.2 ∈
      mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))) :
    AnalyticAt ℂ (fun w : (ℂ × ℂ) × MixedCoefficientPoint S =>
      mixedSmallFullPolynomial S ν l J (smallInverseRatio g E (zf w, y2),
        (fastSlotAt g (zf w) .shift trivial, fastCoefficientPoint Y y2 + w.2))) v := by
  have hDA : AnalyticAt ℂ (fun w => zf w (fastSlotEquiv g ⟨.shift, trivial⟩)) v :=
    smallHead_coord_analyticAt hz _
  have hptA : AnalyticAt ℂ (fun w : (ℂ × ℂ) × MixedCoefficientPoint S =>
      fastCoefficientPoint Y y2 + w.2) v :=
    analyticAt_const.add analyticAt_snd
  have hWA := hinv.prod (hDA.prod hptA)
  have hmem : (zf v (fastSlotEquiv g ⟨.shift, trivial⟩), fastCoefficientPoint Y y2 + v.2) ∈
      mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) :=
    ⟨hD, hpt⟩
  have hpolyAt := I.charges.polynomial_analytic ν hν l J
    (smallInverseRatio g E (zf v, y2), (zf v (fastSlotEquiv g ⟨.shift, trivial⟩),
      fastCoefficientPoint Y y2 + v.2)) hmem
  exact AnalyticAt.comp_of_eq (g := mixedSmallFullPolynomial S ν l J) hpolyAt hWA rfl

set_option maxHeartbeats 1000000 in
/-- The stage-true base value, as a function of the shifted small arguments and coefficient point, is analytic at a
shift `v` where the shifted values satisfy the room conditions. -/
private theorem smallHead_trueBase_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (ν : ℝ) (hν : 0 ≤ ν) (J : ℕ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (hy : y.2 ∈ Y.ordinaryDomain)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hunit : g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 *
      smallSlotShift g ν v.1 y.1 t) ≠ 0)
    (hθo : (g.leadingCoeff (otherMixedClock 0) : ℂ) *
      (1 + smallTheta g (otherMixedClock 0) (smallSlotShift g ν v.1 y.1)) ≠ 0)
    (hD : ‖smallSlotShift g ν v.1 y.1 (fastSlotEquiv g ⟨.shift, trivial⟩)‖ < 1 / 2)
    (hpt : fastCoefficientPoint Y y.2 + v.2 ∈
      mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))) :
    AnalyticAt ℂ (fun w : (ℂ × ℂ) × MixedCoefficientPoint S =>
      smallTrueBaseAt g E ν J (smallSlotShift g ν w.1 y.1, y.2) (fastCoefficientPoint Y y.2 + w.2)) v := by
  by_cases hch : ν ∈ smallChargeSet S
  · simp only [smallHead_trueBase_eq_of_mem g ν J _ _ hch]
    have hzA : AnalyticAt ℂ (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => smallSlotShift g ν w.1 y.1) v := by
      have h := smallValue_shiftPoint_analyticAt g Y ν (q := (y, v)) hy
      have h2 := h.comp ((analyticAt_const (v := y)).prod (analyticAt_id (z := v)))
      exact analyticAt_fst.comp (analyticAt_fst.comp h2)
    have hinv := smallHead_inverse_analyticAt g E y.2 (fun w : (ℂ × ℂ) × MixedCoefficientPoint S =>
      smallSlotShift g ν w.1 y.1) hzA hunit
    have hpoly := fun l : ℕ => smallHead_polyTerm_analyticAt g Y G I ν hν J l y.2
      (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => smallSlotShift g ν w.1 y.1) hzA hinv hD hpt
    have hpref := fun l : ℕ => smallHead_prefactor_analyticAt g ν l
      (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => smallSlotShift g ν w.1 y.1) hzA hθo
    have hc : ∀ t, AnalyticAt ℂ (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => smallSlotShift g ν w.1 y.1 t) v :=
      fun t => smallHead_coord_analyticAt hzA t
    have hchA : AnalyticAt ℂ (fun w : (ℂ × ℂ) × MixedCoefficientPoint S =>
        smallChargeFactor g ν (smallSlotShift g ν w.1 y.1)) v := by
      unfold smallChargeFactor
      split_ifs
      · exact analyticAt_const
      · exact hc _
    have hfreeCoord : AnalyticAt ℂ (fun w : (ℂ × ℂ) × MixedCoefficientPoint S =>
        (fastCoefficientPoint Y y.2 + w.2).2.2.1) v :=
      analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_const.add analyticAt_snd)))
    have hfreeA : AnalyticAt ℂ (fun w : (ℂ × ℂ) × MixedCoefficientPoint S =>
        smallFreeTerm S ν (fastSlotAt g (smallSlotShift g ν w.1 y.1) .shift trivial)
          (fastCoefficientPoint Y y.2 + w.2)) v := by
      unfold smallFreeTerm
      split_ifs
      · exact ((hc (fastSlotEquiv g ⟨.shift, trivial⟩)).pow _).mul hfreeCoord
      · exact analyticAt_const.mul hfreeCoord
      · exact analyticAt_const
    have hsum : AnalyticAt ℂ (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => ∑ l ∈ Finset.range
        (mixedSmallClusterBound S ν), smallClockPrefactor g ν l (smallSlotShift g ν w.1 y.1) *
          mixedSmallFullPolynomial S ν l J
            (smallInverseRatio g E (smallSlotShift g ν w.1 y.1, y.2),
              (fastSlotAt g (smallSlotShift g ν w.1 y.1) .shift trivial, fastCoefficientPoint Y y.2 + w.2))) v :=
      smallHead_analyticAt_finset_sum (Finset.range (mixedSmallClusterBound S ν))
        (fun (l : ℕ) (w : (ℂ × ℂ) × MixedCoefficientPoint S) => smallClockPrefactor g ν l (smallSlotShift g ν w.1 y.1) *
          mixedSmallFullPolynomial S ν l J
            (smallInverseRatio g E (smallSlotShift g ν w.1 y.1, y.2),
              (fastSlotAt g (smallSlotShift g ν w.1 y.1) .shift trivial, fastCoefficientPoint Y y.2 + w.2)))
        (fun (l : ℕ) _ => (hpref l).mul (hpoly l))
    exact hfreeA.add (hchA.mul hsum)
  · simp only [smallHead_trueBase_eq_zero g ν J _ _ hch]
    exact analyticAt_const

/-- The free-term bound on the `64 β` coefficient room. -/
private noncomputable def smallHeadFreeBound {S : MixedSpec} (G : MixedTreeCoefficients S) : ℝ :=
  ‖(S.stateCenter : ℂ)‖ + 2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S))

/-- The bound of the truncated polynomial of degree at most `N`, with inverse ratio at most `H`. -/
private noncomputable def smallHeadPolyBound {S : MixedSpec} (G : MixedTreeCoefficients S) (ν : ℝ) (N : ℕ)
    (H : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (N + 1),
    2 * (∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν (mixedSmallInverseIndex S ν q) T) * H ^ q

/-- The sum of the clock-power prefactor bounds. -/
private noncomputable def smallHeadSumBound {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
    (g.leadingCoeff 0 * (5 / 4)) ^ (l + mixedSmallInverseShift S ν) *
      ((g.leadingCoeff (otherMixedClock 0) * (3 / 4))⁻¹) ^ mixedSmallInverseShift S ν

private theorem smallHeadFreeBound_nonneg {S : MixedSpec} (G : MixedTreeCoefficients S) :
    0 ≤ smallHeadFreeBound G := by
  unfold smallHeadFreeBound
  have hβ : 0 < mixedContourBase (mixedRoomData S) :=
    lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  exact add_nonneg (norm_nonneg _)
    (div_nonneg (by linarith [G.input_positive]) (mul_nonneg (by norm_num) hβ.le))

private theorem smallHeadSumBound_nonneg {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) : 0 ≤ smallHeadSumBound g ν := by
  unfold smallHeadSumBound
  apply Finset.sum_nonneg
  intro l _
  have hld : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hlo : 0 < g.leadingCoeff (otherMixedClock 0) := g.leading_pos _
  exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (inv_nonneg.mpr (by linarith)) _)

/-- The polynomial bound is nonnegative when the majorants are. -/
private theorem smallHeadPolyBound_nonneg {S : MixedSpec} (G : MixedTreeCoefficients S) (ν : ℝ) (N : ℕ) (H : ℝ)
    (hmaj : ∀ (e : ℤ) (T : OrderedMixedTree S), 0 ≤ mixedSmallSeparatedMajorant G ν e T) (hH : 0 ≤ H) :
    0 ≤ smallHeadPolyBound G ν N H := by
  unfold smallHeadPolyBound
  apply Finset.sum_nonneg
  intro q _
  have hm : 0 ≤ ∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν (mixedSmallInverseIndex S ν q) T :=
    tsum_nonneg (fun T => hmaj _ T)
  exact mul_nonneg (mul_nonneg (by norm_num) hm) (pow_nonneg hH _)

/-- The stage-true base value at a shift with slots below `2 s` and coefficient point in the `64 β` room is bounded
independently of the degree truncation `J ≤ N`, the bin and the point. -/
private theorem smallHead_trueBase_norm_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (I : MixedSmallInputs G) (ν : ℝ) (hν : 0 ≤ ν) (N J : ℕ) (hJ : J ≤ N)
    (s c : ℝ) (hs : 0 < s) (hs16 : s ≤ 1 / 16) (hc : 0 < c)
    (hT : s * ∑ s' : FastSlotIndex g, (‖fastThetaCoeff g 0 s'.1‖ + ‖fastThetaCoeff g 1 s'.1‖) ≤ 1 / 8)
    (y2 : ComplexSpace n) (hu : 2048 * c < ‖g.ratioUnit E y2‖)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ 2 * s)
    (pt : MixedCoefficientPoint S)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))) :
    ‖smallTrueBaseAt g E ν J (z, y2) pt‖ ≤
      smallHeadFreeBound G + smallHeadSumBound g ν * smallHeadPolyBound G ν N (1 / c) := by
  have hD : ‖z (fastSlotEquiv g ⟨.shift, trivial⟩)‖ < 1 / 2 := by
    have := hz (fastSlotEquiv g ⟨.shift, trivial⟩)
    linarith
  have hD1 : ‖z (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ≤ 1 := by
    have := hz (fastSlotEquiv g ⟨.shift, trivial⟩)
    linarith
  obtain ⟨_, hIR⟩ := smallHead_inverseRatio_bound g E (z, y2) s c hs hs16 hc hT hz hu
  have hfree0 := smallHeadFreeBound_nonneg G
  have hsum0 := smallHeadSumBound_nonneg g ν
  have hpoly0 := smallHeadPolyBound_nonneg G ν N (1 / c) (fun e T => I.normal.majorant_nonnegative ν e T)
    (by positivity)
  by_cases hch : ν ∈ smallChargeSet S
  · rw [smallHead_trueBase_eq_of_mem g ν J (z, y2) pt hch]
    -- the free term
    have hfreeB : ‖smallFreeTerm S ν (fastSlotAt g (z, y2).1 .shift trivial) pt‖ ≤ smallHeadFreeBound G := by
      have hpt' := hpt
      simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_setOf_eq] at hpt'
      have hstate : ‖pt.2.2.1‖ ≤ smallHeadFreeBound G := by
        unfold smallHeadFreeBound
        have h1 : ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ < 2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)) :=
          hpt'.2.2.1
        have h3 : ‖pt.2.2.1‖ ≤ ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ + ‖(S.stateCenter : ℂ)‖ := by
          have := norm_add_le (pt.2.2.1 - (S.stateCenter : ℂ)) (S.stateCenter : ℂ)
          simpa using this
        linarith
      unfold smallFreeTerm
      split_ifs
      · rw [norm_mul, norm_pow]
        calc ‖fastSlotAt g (z, y2).1 .shift trivial‖ ^ mixedRateDenominator S * ‖pt.2.2.1‖
            ≤ 1 * ‖pt.2.2.1‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hD1) (norm_nonneg _)
          _ ≤ smallHeadFreeBound G := by linarith [hstate]
      · rw [norm_mul, norm_one, one_mul]
        linarith [hstate]
      · simp only [norm_zero]
        exact hfree0
    have hcharge : ‖smallChargeFactor g ν (z, y2).1‖ ≤ 1 := by
      unfold smallChargeFactor
      split_ifs
      · simp
      · unfold fastSlotAt
        exact (hz _).trans (by linarith)
    have hB0 : ∀ q : ℕ, 0 ≤ 2 * ∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν (mixedSmallInverseIndex S ν q) T :=
      fun q => mul_nonneg (by norm_num) (tsum_nonneg (fun T => I.normal.majorant_nonnegative ν _ T))
    have hw2 : (fastSlotAt g (z, y2).1 .shift trivial, pt) ∈
        mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) := ⟨hD, hpt⟩
    have hsumB : ‖∑ l ∈ Finset.range (mixedSmallClusterBound S ν), smallClockPrefactor g ν l (z, y2).1 *
        mixedSmallFullPolynomial S ν l J (smallInverseRatio g E (z, y2),
          (fastSlotAt g (z, y2).1 .shift trivial, pt))‖ ≤
        smallHeadSumBound g ν * smallHeadPolyBound G ν N (1 / c) := by
      refine (norm_sum_le _ _).trans ?_
      rw [smallHeadSumBound, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul]
      have hK0 : 0 ≤ (g.leadingCoeff 0 * (5 / 4)) ^ (l + mixedSmallInverseShift S ν) *
          ((g.leadingCoeff (otherMixedClock 0) * (3 / 4))⁻¹) ^ mixedSmallInverseShift S ν := by
        have hld : 0 < g.leadingCoeff 0 := g.leading_pos 0
        have hlo : 0 < g.leadingCoeff (otherMixedClock 0) := g.leading_pos _
        exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
      have hpv := smallHead_fullPoly_norm_le S ν l J N hJ (smallInverseRatio g E (z, y2)) (1 / c)
        (by positivity) hIR (fastSlotAt g (z, y2).1 .shift trivial, pt)
        (fun q => 2 * ∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν (mixedSmallInverseIndex S ν q) T)
        hB0 (fun q _ => I.charges.bounded ν hν l (mixedSmallInverseIndex S ν q) _ hw2)
      exact mul_le_mul (smallHead_clockPrefactor_norm_le g ν l s hs hs16 hT z hz) hpv (norm_nonneg _) hK0
    refine (norm_add_le _ _).trans (add_le_add hfreeB ?_)
    rw [norm_mul]
    exact (mul_le_mul hcharge hsumB (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [smallHead_trueBase_eq_zero g ν J (z, y2) pt hch]
    simp only [norm_zero]
    exact add_nonneg hfree0 (mul_nonneg hsum0 hpoly0)

/-- A radius below the given margins and with the damping product under the logarithm bound. -/
private theorem smallHead_radius_exists (B L A I P : ℝ) (hB : 0 ≤ B) (hL : 0 < L) (hA : 0 < A) (hI : 0 < I)
    (hP : 0 < P) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 64 ∧ B * ρ ≤ L ∧ ρ ≤ A ∧ ρ ≤ I ∧ ρ ≤ P := by
  refine ⟨min (1 / 64) (min (L / (B + 1)) (min A (min I P))), ?_, min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (lt_min (div_pos hL (by linarith)) (lt_min hA (lt_min hI hP)))
  · have h2 : min (1 / 64) (min (L / (B + 1)) (min A (min I P))) ≤ L / (B + 1) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 < min (1 / 64) (min (L / (B + 1)) (min A (min I P))) :=
      lt_min (by norm_num) (lt_min (div_pos hL (by linarith)) (lt_min hA (lt_min hI hP)))
    have h3 := (le_div_iff₀ (by linarith : (0 : ℝ) < B + 1)).mp h2
    nlinarith
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- The head jet at the retirement transition is bounded independently of the bin on the `7/4` slot polydisc, the
inverse slot included: its truncation degree is at most `N`. Source: `08-mixed.tex:1130–1135,1166–1183`.

Proof sketch. As `fastRetirementHead_jet_bound` (FastBinTransitionEstimate.lean:6253). Jets: `norm_mixedOutputJet_le`
(FastJetCauchy.lean:195) on a fixed ball of radius `ρ₀` in `v` (`ρ₀` as in `smallValue_true_uniform_bound`,
SmallPrefixBall.lean:2414: `min (1/64) (log (9/8) / (Bcoef + 1))` and the coefficient margins `rA/8, rI/8, rP/8`), on which
the shifted slots stay below `2 κ.slot` and the shifted coefficient point in the `64 β` room. At such a shifted point: the
free term is bounded on the coefficient box; `smallChargeFactor` and `smallClockPrefactor` by fixed constants (corrections
`≤ 1/4`, slots `≤ 1`); `‖smallInverseRatio‖ ≤ (5/3) ‖y.1 i0‖ / ‖ratioUnit‖ ≤ (5/3)(2 κ.slot)/(2048 κ.cutoff)`; and
`mixedSmallFullPolynomial S ν l J` with `J ≤ N` is a sum of at most `N + 1` terms, each bounded by
`mixedSmall_dampingSeries_analytic_bound` (`I.normal`) times a fixed power. The bound is a constant of `N`, the word and
`κ`, independent of `p`. -/
theorem smallRetirementHead_bound {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (ν : ℝ) (hν : 0 ≤ ν) (N : ℕ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ (fastChartData A).ordinaryDomain →
      fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G →
      (∀ t, ‖y.1 t‖ ≤ 7 / 4 * κ.slot) →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖smallRetirementHead g (fastChartData A) word κ.gevrey ν p N y‖ ≤ M₀ := by
  obtain ⟨K₀, hK₀, hjet⟩ := norm_mixedOutputJet_le C word
  have hβ : 0 < mixedContourBase (mixedRoomData S) :=
    lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hA0 : 0 < 2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)) :=
    div_pos (by linarith [G.amplitude_positive]) (mul_pos (by norm_num) hβ)
  have hI0 : 0 < 2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S)) :=
    div_pos (by linarith [G.input_positive]) (mul_pos (by norm_num) hβ)
  have hP0 : 0 < 2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S)) :=
    div_pos (by linarith [G.parameter_positive]) (mul_pos (by norm_num) hβ)
  have hlog : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hBc0 : 0 ≤ ‖(fastChargeWeight ν : ℂ)‖ + ‖(mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)‖ +
      ‖((smallOmega S : ℝ) : ℂ)‖ := by positivity
  obtain ⟨ρ, hρpos, hρ1, hρB, hρA, hρI, hρP⟩ := smallHead_radius_exists _ _ _ _ _ hBc0 hlog hA0 hI0 hP0
  have hT : κ.slot * ∑ s' : FastSlotIndex g, (‖fastThetaCoeff g 0 s'.1‖ + ‖fastThetaCoeff g 1 s'.1‖) ≤ 1 / 8 := by
    have h := κ.slot_small
    rw [mul_add, mul_one] at h
    linarith [κ.slot_pos]
  have hpoly0 := smallHeadPolyBound_nonneg G ν N (1 / κ.cutoff)
    (fun e T => I.normal.majorant_nonnegative ν e T) (by have := κ.cutoff_pos; positivity)
  have hM₁ : 0 ≤ smallHeadFreeBound G + smallHeadSumBound g ν * smallHeadPolyBound G ν N (1 / κ.cutoff) :=
    add_nonneg (smallHeadFreeBound_nonneg G) (mul_nonneg (smallHeadSumBound_nonneg g ν) hpoly0)
  refine ⟨K₀ * (smallHeadFreeBound G + smallHeadSumBound g ν * smallHeadPolyBound G ν N (1 / κ.cutoff)) /
    ρ ^ word.length, div_nonneg (mul_nonneg hK₀ hM₁) (pow_nonneg hρpos.le _), ?_⟩
  intro p y hy hcoef hslots hu
  have hzv : ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < ρ →
      ∀ t, ‖smallSlotShift g ν v.1 y.1 t‖ ≤ 2 * κ.slot := by
    intro v hv t
    exact smallHead_slotShift_norm_le g ν κ.slot ρ κ.slot_pos v.1 ((norm_fst_le v).trans hv.le) hρ1 hρB y.1
      hslots t
  have hpt : ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < ρ →
      fastCoefficientPoint (fastChartData A) y.2 + v.2 ∈
        mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := by
    intro v hv
    exact smallHead_coeff_shift_mem G (mixedContourBase (mixedRoomData S)) hβ ρ _ v.2 hcoef
      ((norm_snd_le v).trans hv.le) hρA hρI hρP
  have hball : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ,
      ‖smallTrueBaseAt g (fastExtension D) ν (min N (fastGevreyDegree κ.gevrey p))
        (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2)‖ ≤
        smallHeadFreeBound G + smallHeadSumBound g ν * smallHeadPolyBound G ν N (1 / κ.cutoff) := by
    intro v hv
    have hv' : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    exact smallHead_trueBase_norm_le g G I ν hν N _ (min_le_left _ _) κ.slot κ.cutoff κ.slot_pos κ.slot_le
      κ.cutoff_pos hT y.2 hu (smallSlotShift g ν v.1 y.1) (hzv v hv') _ (hpt v hv')
  have hana : AnalyticOnNhd ℂ (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
      smallTrueBaseAt g (fastExtension D) ν (min N (fastGevreyDegree κ.gevrey p))
        (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2))
      (Metric.ball 0 ρ) := by
    intro v hv
    have hv' : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hz := hzv v hv'
    have hθbd : ‖smallTheta g (otherMixedClock 0) (smallSlotShift g ν v.1 y.1)‖ ≤ 1 / 4 :=
      (smallHead_theta_norm_le g (otherMixedClock 0) _ (2 * κ.slot) hz).trans (by linarith)
    have hunit : g.ratioUnit (fastExtension D) y.2 * (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 *
        smallSlotShift g ν v.1 y.1 t) ≠ 0 := by
      apply mul_ne_zero
      · intro h0
        rw [h0, norm_zero] at hu
        linarith [κ.cutoff_pos]
      · intro h0
        have key : 3 / 4 ≤ ‖1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 *
            smallSlotShift g ν v.1 y.1 t‖ :=
          (smallHead_inverseRatio_bound g (fastExtension D) (smallSlotShift g ν v.1 y.1, y.2) κ.slot κ.cutoff
            κ.slot_pos κ.slot_le κ.cutoff_pos hT hz hu).1
        rw [h0, norm_zero] at key
        linarith
    have hθo : (g.leadingCoeff (otherMixedClock 0) : ℂ) *
        (1 + smallTheta g (otherMixedClock 0) (smallSlotShift g ν v.1 y.1)) ≠ 0 := by
      apply mul_ne_zero
      · exact Complex.ofReal_ne_zero.mpr (g.leading_pos (otherMixedClock 0)).ne'
      · intro h0
        have key : 3 / 4 ≤ ‖1 + smallTheta g (otherMixedClock 0) (smallSlotShift g ν v.1 y.1)‖ :=
          (smallHead_one_add_norm _ hθbd).1
        rw [h0, norm_zero] at key
        linarith
    have hD : ‖smallSlotShift g ν v.1 y.1 (fastSlotEquiv g ⟨.shift, trivial⟩)‖ < 1 / 2 := by
      have := hz (fastSlotEquiv g ⟨.shift, trivial⟩)
      linarith [κ.slot_le]
    exact smallHead_trueBase_analyticAt g (fastChartData A) G I ν hν (min N (fastGevreyDegree κ.gevrey p)) y hy v
      hunit hθo hD (hpt v hv')
  have key := hjet _ ρ _ hρpos hana (fun v hv => hball v hv)
  unfold smallRetirementHead
  exact key

end Hilbert16.MixedLayers

