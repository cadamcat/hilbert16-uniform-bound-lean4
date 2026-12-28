import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastJetUniformBound
import Hilbert16.MixedLayers.Weighted.Pending.FastJointWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastTrueTruncationBase
import Hilbert16.MixedLayers.Weighted.Pending.FastValueJointAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
/-!
# Word jets of neighbouring inverse-ratio truncations

The word-jet form of `fastBaseValueAt_true_truncation_diff`: after the ratio transition the word jets of the
presentation values of bins `p ≤ p'` differ by at most a constant times `2^{-Q_p}` on the points of the `7/4` rooms where
the series of the larger degree is dominated with ratio `5/12`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem diff_fast_amplitudes_norm_le (u : MixedCoefficientPoint S) :
    ‖fastAmplitudes u‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [fastAmplitudes, Fin.append_left]
    exact (norm_le_pi_norm u.1 j).trans (norm_fst_le u)
  · intro j
    simp only [fastAmplitudes, Fin.append_right]
    exact (norm_le_pi_norm u.2.1 j).trans ((norm_fst_le u.2).trans (norm_snd_le u))

private theorem diff_fast_amplitudes_add (u v : MixedCoefficientPoint S) :
    fastAmplitudes (u + v) = fastAmplitudes u + fastAmplitudes v := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> simp [fastAmplitudes, Fin.append_left, Fin.append_right]

private theorem diff_fast_exp_shift_norm_le (s r : ℝ) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖Complex.exp (-(s : ℂ) * z)‖ ≤ Real.exp (|s| * r) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc (-(s : ℂ) * z).re ≤ ‖-(s : ℂ) * z‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ = |s| * ‖z‖ := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |s| * r := mul_le_mul_of_nonneg_left hz (abs_nonneg s)

private theorem diff_fast_slotShift_norm_lt_two {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (ν ρ B : ℝ)
    (hρ : 0 ≤ ρ) (hBν : |fastChargeWeight ν| ≤ B)
    (hBω : |(fastOmega S : ℝ)| ≤ B) (hfactor : (1 + ρ) * Real.exp (B * ρ) < 8 / 7)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot)
    (v : ℂ × ℂ) (hv : ∀ c, ‖fastClockShift v c‖ ≤ ρ) :
    ∀ t, ‖fastSlotShift g (fastOmega S : ℝ) ν v z t‖ < 2 * κ.slot := by
  intro t
  have hA : 0 < 7 / 4 * κ.slot := mul_pos (by norm_num) κ.slot_pos
  have hB0 : 0 ≤ B := (abs_nonneg (fastChargeWeight ν)).trans hBν
  have hcharge : ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 1)‖ ≤
      Real.exp (B * ρ) := by
    calc ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 1)‖
        ≤ Real.exp (|fastChargeWeight ν| * ρ) := diff_fast_exp_shift_norm_le _ _ _ (hv 1)
      _ ≤ Real.exp (B * ρ) := Real.exp_le_exp.mpr (by gcongr)
  have hshift : ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖ ≤
      Real.exp (B * ρ) := by
    calc ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖
        ≤ Real.exp (|(fastOmega S : ℝ)| * ρ) := diff_fast_exp_shift_norm_le _ _ _ (hv 0)
      _ ≤ Real.exp (B * ρ) := Real.exp_le_exp.mpr (by gcongr)
  have hshiftTerm : ‖fastSlotAt g z .shift trivial‖ ≤ 7 / 4 * κ.slot := by
    unfold fastSlotAt
    exact hz _
  have hlead (c : Fin 2) : ‖fastSlotAt g z (.leadInverse c) (by trivial)‖ ≤ 7 / 4 * κ.slot := by
    unfold fastSlotAt
    exact hz _
  have hordinary : ‖(z t + fastClockShift v 0 * fastSlotAt g z .shift trivial) *
      Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖ < 2 * κ.slot := by
    rw [norm_mul]
    have hsum : ‖z t + fastClockShift v 0 * fastSlotAt g z .shift trivial‖ ≤
        (1 + ρ) * (7 / 4 * κ.slot) := by
      calc ‖z t + fastClockShift v 0 * fastSlotAt g z .shift trivial‖
          ≤ ‖z t‖ + ‖fastClockShift v 0 * fastSlotAt g z .shift trivial‖ := norm_add_le _ _
        _ ≤ 7 / 4 * κ.slot + ρ * (7 / 4 * κ.slot) := by
          gcongr
          · exact hz t
          · rw [norm_mul]
            exact mul_le_mul (hv 0) hshiftTerm (norm_nonneg _) hρ
        _ = (1 + ρ) * (7 / 4 * κ.slot) := by ring
    calc ‖z t + fastClockShift v 0 * fastSlotAt g z .shift trivial‖ *
          ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖
        ≤ ((1 + ρ) * (7 / 4 * κ.slot)) * Real.exp (B * ρ) :=
          mul_le_mul hsum hshift (norm_nonneg _) (by positivity)
      _ = ((1 + ρ) * Real.exp (B * ρ)) * (7 / 4 * κ.slot) := by ring
      _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) := mul_lt_mul_of_pos_right hfactor hA
      _ = 2 * κ.slot := by ring
  have htheta (c : Fin 2) :
      ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)‖ < 2 * κ.slot := by
    calc ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)‖
        ≤ (1 + ρ) * (7 / 4 * κ.slot) := by
          calc _ ≤ ‖z t‖ + ‖fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)‖ := norm_add_le _ _
            _ ≤ 7 / 4 * κ.slot + ρ * (7 / 4 * κ.slot) := by
              gcongr
              · exact hz t
              · rw [norm_mul]
                exact mul_le_mul (hv c) (hlead c) (norm_nonneg _) hρ
            _ = (1 + ρ) * (7 / 4 * κ.slot) := by ring
      _ ≤ (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by
          have hExp : 1 ≤ Real.exp (B * ρ) := Real.one_le_exp_iff.mpr (mul_nonneg hB0 hρ)
          have hfactor' : 1 + ρ ≤ (1 + ρ) * Real.exp (B * ρ) := by
            calc 1 + ρ = (1 + ρ) * 1 := by ring
              _ ≤ (1 + ρ) * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hExp (by positivity)
          calc (1 + ρ) * (7 / 4 * κ.slot) ≤
                ((1 + ρ) * Real.exp (B * ρ)) * (7 / 4 * κ.slot) :=
                  mul_le_mul_of_nonneg_right hfactor' (by positivity)
            _ = (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by ring
      _ < 2 * κ.slot := by
          calc _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) := by
                exact mul_lt_mul_of_pos_right hfactor (by positivity)
            _ = 2 * κ.slot := by ring
  have hsimple : ‖z t‖ * Real.exp (B * ρ) < 2 * κ.slot := by
    calc ‖z t‖ * Real.exp (B * ρ)
        ≤ (7 / 4 * κ.slot) * Real.exp (B * ρ) := mul_le_mul_of_nonneg_right (hz t) (by positivity)
      _ = 1 * ((7 / 4 * κ.slot) * Real.exp (B * ρ)) := by ring
      _ ≤ (1 + ρ) * ((7 / 4 * κ.slot) * Real.exp (B * ρ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by ring
      _ < 2 * κ.slot := by
          calc _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) := by
                exact mul_lt_mul_of_pos_right hfactor (by positivity)
            _ = 2 * κ.slot := by ring
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge =>
      simp only [fastSlotShift, hs]
      calc ‖z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 1)‖
          = ‖z t‖ * ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 1)‖ := norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hcharge (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shift =>
      simp only [fastSlotShift, hs]
      calc ‖z t * Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖
          = ‖z t‖ * ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖ := norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hshift (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shiftNode l =>
      simp only [fastSlotShift, hs]
      calc ‖z t * Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖
          = ‖z t‖ * ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖ := norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hshift (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shiftOrdinary =>
      simp only [fastSlotShift, hs]
      simpa [otherMixedClock] using hordinary
  | inverse =>
      simpa [fastSlotShift, hs] using
        (lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos]))
  | thetaNode c l =>
      simpa [fastSlotShift, hs] using
        (lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos]))
  | thetaOrdinary c =>
      simp only [fastSlotShift, hs]
      exact htheta c
  | leadInverse c =>
      simpa [fastSlotShift, hs] using
        (lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos]))

private theorem diff_fast_correction_shift_close {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (ν ρ : ℝ) (hρ : 0 ≤ ρ) (c : Fin 2) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot)
    (hv : ∀ c, ‖fastClockShift v c‖ ≤ ρ) :
    ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        fastSlotShift g (fastOmega S : ℝ) ν v z t -
      ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ ≤ ρ / 4 := by
  have hlead (c : Fin 2) : ‖fastSlotAt g z (.leadInverse c) (by trivial)‖ ≤ 2 * κ.slot := by
    unfold fastSlotAt
    exact (hz _).trans (by nlinarith [κ.slot_pos])
  have hleadTerm (c : Fin 2) :
      ‖fastThetaCoeff g c (.thetaOrdinary c) *
        (fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial))‖ ≤
      ‖fastThetaCoeff g c (.thetaOrdinary c)‖ * (ρ * (2 * κ.slot)) := by
    calc ‖fastThetaCoeff g c (.thetaOrdinary c) *
          (fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial))‖ =
        ‖fastThetaCoeff g c (.thetaOrdinary c)‖ *
          (‖fastClockShift v c‖ * ‖fastSlotAt g z (.leadInverse c) (by trivial)‖) := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖fastThetaCoeff g c (.thetaOrdinary c)‖ * (ρ * (2 * κ.slot)) := by
            apply mul_le_mul_of_nonneg_left
            · calc ‖fastClockShift v c‖ * ‖fastSlotAt g z (.leadInverse c) (by trivial)‖
                  ≤ ρ * ‖fastSlotAt g z (.leadInverse c) (by trivial)‖ :=
                    mul_le_mul_of_nonneg_right (hv c) (norm_nonneg _)
                _ ≤ ρ * (2 * κ.slot) := mul_le_mul_of_nonneg_left (hlead c) hρ
            · exact norm_nonneg _
  have hterm : ∀ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
      (fastSlotShift g (fastOmega S : ℝ) ν v z t - z t)‖ ≤
        ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (ρ * (2 * κ.slot)) := by
    intro t
    cases hs : ((fastSlotEquiv g).symm t).1 with
    | thetaOrdinary c' =>
        by_cases hcc : c' = c
        · subst c'
          have hshift : fastSlotShift g (fastOmega S : ℝ) ν v z t =
              z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial) := by
            simp [fastSlotShift, hs]
          rw [hshift]
          have hdiff : (z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)) - z t =
              fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial) := by abel
          rw [hdiff]
          exact hleadTerm c
        · simp [fastSlotShift, fastThetaCoeff, hs, hcc]
    | charge => simp [fastSlotShift, fastThetaCoeff, hs]
    | shift => simp [fastSlotShift, fastThetaCoeff, hs]
    | shiftNode l => simp [fastSlotShift, fastThetaCoeff, hs]
    | shiftOrdinary => simp [fastSlotShift, fastThetaCoeff, hs]
    | inverse => simp [fastSlotShift, fastThetaCoeff, hs]
    | thetaNode c' l =>
        have hrhs : 0 ≤ ‖fastThetaCoeff g c (.thetaNode c' l)‖ * (ρ * (2 * κ.slot)) :=
          mul_nonneg (norm_nonneg _) (mul_nonneg hρ (mul_nonneg (by norm_num) κ.slot_pos.le))
        simpa [fastSlotShift, hs] using hrhs
    | leadInverse c' => simp [fastSlotShift, fastThetaCoeff, hs]
  have hcoeff :
      (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ≤
        ∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) := by
    have heq : (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) =
        ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ := by
      exact (fastSlotEquiv g).symm.sum_comp (fun s => ‖fastThetaCoeff g c s.1‖)
    rw [heq]
    have hc_cases : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hc_cases with hc | hc
    · rw [hc]
      refine Finset.sum_le_sum fun s hs => ?_
      nlinarith [norm_nonneg (fastThetaCoeff g 1 s.1)]
    · rw [hc]
      refine Finset.sum_le_sum fun s hs => ?_
      nlinarith [norm_nonneg (fastThetaCoeff g 0 s.1)]
  have hsum_bound : κ.slot *
      (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) ≤ 1 / 8 := by
    have hterms : 0 ≤ ∑ s : FastSlotIndex g,
        (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [κ.slot_small]
  have hsum :
      ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          (fastSlotShift g (fastOmega S : ℝ) ν v z t - z t)‖ ≤
        (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) * (ρ * (2 * κ.slot)) := by
    calc _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          (fastSlotShift g (fastOmega S : ℝ) ν v z t - z t)‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (ρ * (2 * κ.slot)) :=
          Finset.sum_le_sum fun t ht => hterm t
      _ = _ := by rw [← Finset.sum_mul]
  calc ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          fastSlotShift g (fastOmega S : ℝ) ν v z t -
        ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ =
      ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          (fastSlotShift g (fastOmega S : ℝ) ν v z t - z t)‖ := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t ht
        ring
    _ ≤ (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) * (ρ * (2 * κ.slot)) := hsum
    _ ≤ (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) * (ρ * (2 * κ.slot)) := by
        exact mul_le_mul_of_nonneg_right hcoeff
          (mul_nonneg hρ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) κ.slot_pos.le))
    _ = ρ * 2 * (κ.slot *
          (∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖))) := by ring
    _ ≤ ρ * 2 * (1 / 8) := by gcongr
    _ = ρ / 4 := by ring

/-- The word jet of a holomorphic function is holomorphic. -/
private theorem mixedOutputJet_analyticOnNhd (C : MixedCertificate K S)
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)}
    {f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
      have hdir : AnalyticOnNhd ℂ
          (fun x => fderiv ℂ (mixedOutputJet C f rest) x
            (mixedDirection (C.layout (Pi.single j 1)))) U :=
        (ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd
          ih.fderiv
      simpa only [mixedOutputJet] using hdir

/-- The word jet of a difference of holomorphic functions is the difference of their word jets. -/
private theorem mixedOutputJet_eqOn_sub (C : MixedCertificate K S)
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)}
    (hU : IsOpen U) {f g : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (word : List (Fin a)) :
    EqOn (mixedOutputJet C (fun x => f x - g x) word)
      (fun x => mixedOutputJet C f word x - mixedOutputJet C g word x) U := by
  induction word with
  | nil => intro v hv; rfl
  | cons j rest ih =>
      intro v hv
      have hA : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U :=
        mixedOutputJet_analyticOnNhd C hf rest
      have hB : AnalyticOnNhd ℂ (mixedOutputJet C g rest) U :=
        mixedOutputJet_analyticOnNhd C hg rest
      have hEq : mixedOutputJet C (fun x => f x - g x) rest =ᶠ[nhds v]
          (fun x => mixedOutputJet C f rest x - mixedOutputJet C g rest x) := by
        filter_upwards [hU.mem_nhds hv] with x hx
        exact ih hx
      have hderiv : fderiv ℂ (mixedOutputJet C (fun x => f x - g x) rest) v =
          fderiv ℂ (mixedOutputJet C f rest - mixedOutputJet C g rest) v :=
        Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (F := ℂ) hEq
      calc mixedOutputJet C (fun x => f x - g x) (j :: rest) v
          = fderiv ℂ (mixedOutputJet C (fun x => f x - g x) rest) v
              (mixedDirection (C.layout (Pi.single j 1))) := rfl
        _ = fderiv ℂ (mixedOutputJet C f rest - mixedOutputJet C g rest) v
              (mixedDirection (C.layout (Pi.single j 1))) := by rw [hderiv]
        _ = (fderiv ℂ (mixedOutputJet C f rest) v - fderiv ℂ (mixedOutputJet C g rest) v)
              (mixedDirection (C.layout (Pi.single j 1))) := by
            rw [fderiv_sub (hA v hv).differentiableAt (hB v hv).differentiableAt]
        _ = fderiv ℂ (mixedOutputJet C f rest) v (mixedDirection (C.layout (Pi.single j 1))) -
              fderiv ℂ (mixedOutputJet C g rest) v (mixedDirection (C.layout (Pi.single j 1))) := rfl
        _ = mixedOutputJet C f (j :: rest) v - mixedOutputJet C g (j :: rest) v := rfl

set_option maxHeartbeats 3200000 in
/-- After the ratio transition, the word jets of the presentation values of bins `p ≤ p'` differ by at most a constant
times `2^{-Q_p}`, uniformly in the bins, on the points of the `7/4` rooms where the truncated inverse-ratio series of the
larger degree is dominated with ratio `5/12`. Source: `08-mixed.tex:1073–1137,1130–1135,1166–1183,1197–1205`. -/
theorem fastValue_true_truncation_diff {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (p p' : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n), p ≤ p' →
      y.2 ∈ (fastChartData A).ordinaryDomain →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 7 / 4 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ < 7 / 4 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ < 7 / 4 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 7 / 4 * κ.slot) →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      (fastGevreyDegree κ.gevrey p' : ℝ) * κ.gevreyRate *
          ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖ ≤ 5 / 12 →
      ‖fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p y -
          fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p' y‖ ≤
        M₀ * (1 / 2) ^ fastGevreyDegree κ.gevrey p := by
  classical
  obtain ⟨M_b, hM_b, hbase⟩ := fastBaseValueAt_true_truncation_diff (A := A) g Φ κ ν
  obtain ⟨K₀, hK₀, hjet⟩ := norm_mixedOutputJet_le C word
  let B : ℝ := max |fastChargeWeight ν| |(fastOmega S : ℝ)|
  let ρs : ℝ := min (1 / 64) (Real.log (9 / 8) / (B + 1))
  let ρ : ℝ := min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)))
  have hB : 0 ≤ B := by simp [B]
  have hlog : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hρs : 0 < ρs := lt_min (by norm_num) (div_pos hlog (by positivity))
  have hρ : 0 < ρ := by
    change 0 < min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)))
    exact lt_min hρs (lt_min (div_pos κ.amplitude_pos (by norm_num))
      (lt_min (div_pos κ.state_pos (by norm_num)) (div_pos κ.parameter_pos (by norm_num))))
  have hρs' : ρ ≤ ρs := min_le_left _ _
  have hρamp : ρ ≤ κ.amplitude / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρstate : ρ ≤ κ.state / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρparam : ρ ≤ κ.parameter / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsmall : ρ ≤ 1 / 64 := hρs'.trans (min_le_left _ _)
  have hρlog : ρ ≤ Real.log (9 / 8) / (B + 1) := hρs'.trans (min_le_right _ _)
  have hBρ : B * ρ ≤ Real.log (9 / 8) := by
    have h' : ρ * (B + 1) ≤ Real.log (9 / 8) := (le_div_iff₀ (by positivity)).mp hρlog
    calc B * ρ ≤ (B + 1) * ρ := by nlinarith
      _ = ρ * (B + 1) := by ring
      _ ≤ Real.log (9 / 8) := h'
  have hExp : Real.exp (B * ρ) ≤ 9 / 8 := by
    calc Real.exp (B * ρ) ≤ Real.exp (Real.log (9 / 8)) := Real.exp_le_exp.mpr hBρ
      _ = 9 / 8 := Real.exp_log (by norm_num)
  have hfactor : (1 + ρ) * Real.exp (B * ρ) < 8 / 7 := by
    calc (1 + ρ) * Real.exp (B * ρ) ≤ (1 + (1 / 64 : ℝ)) * (9 / 8) := by
          gcongr
      _ < 8 / 7 := by norm_num
  refine ⟨K₀ * M_b / ρ ^ word.length, by positivity, ?_⟩
  intro p p' y hpp hOrd hAmp hState hParam hSlots hFloor hGeom
  let U := fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
  let V := {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) |
    q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
      ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
        fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ U}
  have hU : IsOpen U :=
    fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
  have hF : AnalyticOnNhd ℂ
      (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) U := by
    simpa [U] using fastBaseValueAt_analytic_joint g Φ κ ν true p
  have hshift := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p hU hF
  have hV : IsOpen V ∧ AnalyticOnNhd ℂ
      (fun q => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) V := by
    simpa [V, U] using hshift
  let U' := fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p'
  let V' := {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) |
    q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
      ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
        fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ U'}
  have hU' : IsOpen U' :=
    fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p'
  have hF' : AnalyticOnNhd ℂ
      (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p' q.1 q.2) U' := by
    simpa [U'] using fastBaseValueAt_analytic_joint g Φ κ ν true p'
  have hshift' := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p' hU' hF'
  have hV' : IsOpen V' ∧ AnalyticOnNhd ℂ
      (fun q => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p' q.1 q.2) V' := by
    simpa [V', U'] using hshift'
  let Q := fastPoleRatio g (fastExtension D)
  have hslot2 : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := fun t => by
    have ht := hSlots t
    nlinarith [κ.slot_pos]
  let f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ :=
    fun v => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p y v
  let f' : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ :=
    fun v => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p' y v
  let gdiff : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ := fun v => f v - f' v
  have hShiftFacts : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ,
      (y, v) ∈ V ∧ (y, v) ∈ V' ∧
        ‖gdiff v‖ ≤ M_b * (1 / 2) ^ fastGevreyDegree κ.gevrey p := by
    intro v hv
    have hvnorm : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hvclock : ∀ c : Fin 2, ‖fastClockShift v.1 c‖ ≤ ρ := by
      intro c
      unfold fastClockShift
      split_ifs with hc
      · exact (norm_fst_le v.1).trans ((norm_fst_le v).trans hvnorm.le)
      · exact (norm_snd_le v.1).trans ((norm_fst_le v).trans hvnorm.le)
    let z' := fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1
    let pt := fastCoefficientPoint (fastChartData A) y.2
    let pt' := pt + v.2
    have hSlots' : ∀ t, ‖z' t‖ < 2 * κ.slot := by
      intro t
      simpa [z'] using diff_fast_slotShift_norm_lt_two g κ ν ρ B hρ.le
        (by simp [B]) (by simp [B]) hfactor y.1 hSlots v.1 hvclock t
    have hAmpPert : ‖fastAmplitudes pt'‖ ≤ ‖fastAmplitudes pt‖ + ρ := by
      calc ‖fastAmplitudes pt'‖ = ‖fastAmplitudes pt + fastAmplitudes v.2‖ := by
            simp only [pt', diff_fast_amplitudes_add]
        _ ≤ ‖fastAmplitudes pt‖ + ‖fastAmplitudes v.2‖ := norm_add_le _ _
        _ ≤ ‖fastAmplitudes pt‖ + ‖v.2‖ := add_le_add_right (diff_fast_amplitudes_norm_le _) _
        _ ≤ ‖fastAmplitudes pt‖ + ρ := add_le_add_right (norm_snd_le v |>.trans hvnorm.le) _
    have hAmp' : ‖fastAmplitudes pt'‖ < 2 * κ.amplitude := by
      calc ‖fastAmplitudes pt'‖ ≤ 7 / 4 * κ.amplitude + ρ := hAmpPert.trans (add_le_add_left hAmp ρ)
        _ ≤ 7 / 4 * κ.amplitude + κ.amplitude / 8 := add_le_add_right hρamp _
        _ < 2 * κ.amplitude := by nlinarith [κ.amplitude_pos]
    have hstatePert : ‖v.2.2.2.1‖ ≤ ρ := by
      calc ‖v.2.2.2.1‖ ≤ ‖v.2.2.2‖ := norm_fst_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hvnorm.le
    have hstate' : ‖pt'.2.2.1‖ < 2 * κ.state := by
      have hstateTriangle : ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := by
        simpa [pt'] using (norm_add_le pt.2.2.1 v.2.2.2.1)
      calc ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := hstateTriangle
        _ < 7 / 4 * κ.state + ρ := add_lt_add_of_lt_of_le hState hstatePert
        _ ≤ 2 * κ.state := by nlinarith [hρstate]
    have hparamPert : ‖v.2.2.2.2‖ ≤ ρ := by
      calc ‖v.2.2.2.2‖ ≤ ‖v.2.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hvnorm.le
    have hparam' : ‖pt'.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter := by
      have hsplit : pt'.2.2.2 - complexify S.parameterCenter =
          (pt.2.2.2 - complexify S.parameterCenter) + (v.2).2.2.2 := by
        change (pt.2.2.2 + (v.2).2.2.2) - complexify S.parameterCenter = _
        abel
      rw [hsplit]
      calc ‖(pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2.2‖ ≤
            ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖v.2.2.2.2‖ := norm_add_le _ _
        _ < 7 / 4 * κ.parameter + ρ := add_lt_add_of_lt_of_le hParam hparamPert
        _ ≤ 2 * κ.parameter := by nlinarith [hρparam]
    have hratio : (fastGevreyDegree κ.gevrey p' : ℝ) * κ.gevreyRate *
        ‖(Q.value (z', y.2))⁻¹‖ ≤ 1 / 2 := by
      let N₀ := ∑ t, Q.numerator t y.2 * y.1 t
      let D₀ := ∑ t, Q.denominator t y.2 * y.1 t
      let N₁ := ∑ t, Q.numerator t y.2 * z' t
      let D₁ := ∑ t, Q.denominator t y.2 * z' t
      have hNclose : ‖N₁ - N₀‖ ≤ ρ / 4 := by
        simpa [N₁, N₀, Q, fastPoleRatio] using
          diff_fast_correction_shift_close g κ ν ρ hρ.le 1 v.1 y.1 hSlots hvclock
      have hDclose : ‖D₁ - D₀‖ ≤ ρ / 4 := by
        simpa [D₁, D₀, Q, fastPoleRatio, otherMixedClock] using
          diff_fast_correction_shift_close g κ ν ρ hρ.le 0 v.1 y.1 hSlots hvclock
      obtain ⟨hN₀small, hD₀small⟩ := fastPoleRatio_corrections_small g Φ κ
        (fastExtension D) y.1 hslot2 y.2
      obtain ⟨hN₁small, hD₁small⟩ := fastPoleRatio_corrections_small g Φ κ
        (fastExtension D) z' (fun t => (hSlots' t).le) y.2
      have hN₀low : 3 / 4 ≤ ‖(1 : ℂ) + N₀‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-N₀)
        rw [norm_one, norm_neg, sub_neg_eq_add] at h
        linarith [hN₀small]
      have hN₁low : 3 / 4 ≤ ‖(1 : ℂ) + N₁‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-N₁)
        rw [norm_one, norm_neg, sub_neg_eq_add] at h
        linarith [hN₁small]
      have hD₀low : 3 / 4 ≤ ‖(1 : ℂ) + D₀‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-D₀)
        rw [norm_one, norm_neg, sub_neg_eq_add] at h
        linarith [hD₀small]
      have hNstep : ‖(1 : ℂ) + N₀‖ ≤ ‖(1 : ℂ) + N₁‖ + ρ / 4 := by
        have heq : (1 : ℂ) + N₀ = (1 + N₁) + (N₀ - N₁) := by abel
        rw [heq]
        calc ‖(1 : ℂ) + N₁ + (N₀ - N₁)‖ ≤ ‖(1 : ℂ) + N₁‖ + ‖N₀ - N₁‖ := norm_add_le _ _
          _ = ‖(1 : ℂ) + N₁‖ + ‖N₁ - N₀‖ := by rw [show N₀ - N₁ = -(N₁ - N₀) by abel, norm_neg]
          _ ≤ ‖(1 : ℂ) + N₁‖ + ρ / 4 := add_le_add_right hNclose _
      have hDstep : ‖(1 : ℂ) + D₁‖ ≤ ‖(1 : ℂ) + D₀‖ + ρ / 4 := by
        have heq : (1 : ℂ) + D₁ = (1 + D₀) + (D₁ - D₀) := by abel
        rw [heq]
        calc ‖(1 : ℂ) + D₀ + (D₁ - D₀)‖ ≤ ‖(1 : ℂ) + D₀‖ + ‖D₁ - D₀‖ := norm_add_le _ _
          _ ≤ ‖(1 : ℂ) + D₀‖ + ρ / 4 := add_le_add_right hDclose _
      have hNratio : ‖(1 : ℂ) + N₀‖ ≤ (1 + ρ / 3) * ‖(1 : ℂ) + N₁‖ := by
        have hmul := mul_le_mul_of_nonneg_left hN₁low (by positivity : 0 ≤ ρ / 3)
        calc ‖(1 : ℂ) + N₀‖ ≤ ‖(1 : ℂ) + N₁‖ + ρ / 4 := hNstep
          _ ≤ ‖(1 : ℂ) + N₁‖ + ρ / 3 * ‖(1 : ℂ) + N₁‖ := by linarith
          _ = (1 + ρ / 3) * ‖(1 : ℂ) + N₁‖ := by ring
      have hDratio : ‖(1 : ℂ) + D₁‖ ≤ (1 + ρ / 3) * ‖(1 : ℂ) + D₀‖ := by
        have hmul := mul_le_mul_of_nonneg_left hD₀low (by positivity : 0 ≤ ρ / 3)
        calc ‖(1 : ℂ) + D₁‖ ≤ ‖(1 : ℂ) + D₀‖ + ρ / 4 := hDstep
          _ ≤ ‖(1 : ℂ) + D₀‖ + ρ / 3 * ‖(1 : ℂ) + D₀‖ := by linarith
          _ = (1 + ρ / 3) * ‖(1 : ℂ) + D₀‖ := by ring
      have hunit : 0 < ‖Q.unit y.2‖ := by
        have hcut : 0 < 2048 * κ.cutoff := mul_pos (by norm_num) κ.cutoff_pos
        have hFloor' : 2048 * κ.cutoff < ‖Q.unit y.2‖ := by
          simpa [Q, fastPoleRatio] using hFloor
        exact lt_trans hcut hFloor'
      have hden₀ : 0 < ‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖ :=
        mul_pos hunit (lt_of_lt_of_le (by norm_num) hN₀low)
      have hden₁ : 0 < ‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖ :=
        mul_pos hunit (lt_of_lt_of_le (by norm_num) hN₁low)
      have hdenratio : ‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖ ≤
          (1 + ρ / 3) * (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) := by
        calc ‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖ ≤
              ‖Q.unit y.2‖ * ((1 + ρ / 3) * ‖(1 : ℂ) + N₁‖) :=
                mul_le_mul_of_nonneg_left hNratio (norm_nonneg _)
          _ = (1 + ρ / 3) * (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) := by ring
      have hnumratio : ‖z' Q.inverseSlot * ((1 : ℂ) + D₁)‖ ≤
          (1 + ρ / 3) * ‖y.1 Q.inverseSlot * ((1 : ℂ) + D₀)‖ := by
        have hinvslot : z' Q.inverseSlot = y.1 Q.inverseSlot := by
          let inv : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
          change fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 (fastSlotEquiv g inv) =
            y.1 (fastSlotEquiv g inv)
          unfold fastSlotShift
          rw [Equiv.symm_apply_apply]
        rw [norm_mul, norm_mul, hinvslot]
        calc ‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₁‖ ≤
              ‖y.1 Q.inverseSlot‖ * ((1 + ρ / 3) * ‖(1 : ℂ) + D₀‖) :=
                mul_le_mul_of_nonneg_left hDratio (norm_nonneg _)
          _ = (1 + ρ / 3) * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖) := by ring
      have hval₀ : ((Q.value (y.1, y.2))⁻¹) =
          y.1 Q.inverseSlot * ((1 : ℂ) + D₀) /
            (Q.unit y.2 * ((1 : ℂ) + N₀)) := by
        simp only [RationalPoleRatio.value]
        rw [inv_div]
      have hval₁ : ((Q.value (z', y.2))⁻¹) =
          z' Q.inverseSlot * ((1 : ℂ) + D₁) /
            (Q.unit y.2 * ((1 : ℂ) + N₁)) := by
        simp only [RationalPoleRatio.value]
        rw [inv_div]
      have hnorm₀ : ‖(Q.value (y.1, y.2))⁻¹‖ =
          ‖y.1 Q.inverseSlot * ((1 : ℂ) + D₀)‖ /
            ‖Q.unit y.2 * ((1 : ℂ) + N₀)‖ := by rw [hval₀, norm_div]
      have hnorm₁ : ‖(Q.value (z', y.2))⁻¹‖ =
          ‖z' Q.inverseSlot * ((1 : ℂ) + D₁)‖ /
            ‖Q.unit y.2 * ((1 : ℂ) + N₁)‖ := by rw [hval₁, norm_div]
      have hrel : ‖(Q.value (z', y.2))⁻¹‖ ≤
          (1 + ρ / 3) ^ 2 * ‖(Q.value (y.1, y.2))⁻¹‖ := by
        rw [hnorm₁, hnorm₀, norm_mul, norm_mul, norm_mul, norm_mul]
        have hnumratio' : ‖z' Q.inverseSlot‖ * ‖(1 : ℂ) + D₁‖ ≤
            (1 + ρ / 3) * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖) := by
          simpa only [norm_mul] using hnumratio
        calc ‖z' Q.inverseSlot‖ * ‖(1 : ℂ) + D₁‖ /
              (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) ≤
              ((1 + ρ / 3) * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖)) /
                (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) :=
                  div_le_div_of_nonneg_right hnumratio' hden₁.le
          _ ≤ (1 + ρ / 3) ^ 2 *
                ((‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖) /
                  (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖)) := by
            have hcpos : 0 ≤ 1 + ρ / 3 := by positivity
            have hnum0 : 0 ≤ ‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖ := by positivity
            have hscale : ‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖ ≤
                (1 + ρ / 3) * (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) := hdenratio
            have heq : (1 + ρ / 3) ^ 2 *
                ((‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖) /
                  (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖)) =
                ((1 + ρ / 3) ^ 2 * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖)) /
                  (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖) := by ring
            rw [heq, div_le_div_iff₀ hden₁ hden₀]
            calc ((1 + ρ / 3) * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖)) *
                  (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖) ≤
                ((1 + ρ / 3) * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖)) *
                  ((1 + ρ / 3) * (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖)) :=
                    mul_le_mul_of_nonneg_left hscale (by positivity)
              _ = (1 + ρ / 3) ^ 2 * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖) *
                    (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) := by ring
      have hcfac : (1 + ρ / 3) ^ 2 ≤ 6 / 5 := by
        have hlin : 1 + ρ / 3 ≤ 31 / 30 := by nlinarith
        calc (1 + ρ / 3) ^ 2 ≤ (31 / 30 : ℝ) ^ 2 := by nlinarith
          _ ≤ 6 / 5 := by norm_num
      have hrel' : ‖(Q.value (z', y.2))⁻¹‖ ≤
          (6 / 5) * ‖(Q.value (y.1, y.2))⁻¹‖ := by
        calc _ ≤ (1 + ρ / 3) ^ 2 * ‖(Q.value (y.1, y.2))⁻¹‖ := hrel
          _ ≤ (6 / 5) * ‖(Q.value (y.1, y.2))⁻¹‖ :=
            mul_le_mul_of_nonneg_right hcfac (norm_nonneg _)
      have hcoef : 0 ≤ (fastGevreyDegree κ.gevrey p' : ℝ) * κ.gevreyRate :=
        mul_nonneg (Nat.cast_nonneg _) κ.gevreyRate_pos.le
      calc (fastGevreyDegree κ.gevrey p' : ℝ) * κ.gevreyRate *
            ‖(Q.value (z', y.2))⁻¹‖ ≤
          (fastGevreyDegree κ.gevrey p' : ℝ) * κ.gevreyRate *
            ((6 / 5) * ‖(Q.value (y.1, y.2))⁻¹‖) := mul_le_mul_of_nonneg_left hrel' hcoef
        _ = (6 / 5) * ((fastGevreyDegree κ.gevrey p' : ℝ) * κ.gevreyRate *
            ‖(Q.value (y.1, y.2))⁻¹‖) := by ring
        _ ≤ (6 / 5) * (5 / 12) := by gcongr
        _ = 1 / 2 := by norm_num
    have hN' : ‖∑ t, Q.numerator t y.2 * z' t‖ ≤ 1 / 4 := by
      exact (fastPoleRatio_corrections_small g Φ κ (fastExtension D) z'
        (fun t => (hSlots' t).le) y.2).1
    have hunit : Q.unit y.2 ≠ 0 := by
      have hFloor' : 2048 * κ.cutoff < ‖Q.unit y.2‖ := by
        simpa [Q, fastPoleRatio] using hFloor
      intro hzero
      rw [hzero, norm_zero] at hFloor'
      have := κ.cutoff_pos
      nlinarith
    have hfactorNonzero : (1 : ℂ) + ∑ t, Q.numerator t y.2 * z' t ≠ 0 := by
      intro hzero
      have hsum : ∑ t, Q.numerator t y.2 * z' t = -1 := by
        linear_combination hzero
      have hnorm := hN'
      rw [hsum, norm_neg, norm_one] at hnorm
      norm_num at hnorm
    have hjointOf (q : ℤ) : ((z', y.2), pt') ∈
        fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true q := by
      refine ⟨hOrd, hAmp', hstate', hparam', hSlots', ?_, ?_, hFloor⟩
      · simpa [Q, fastPoleRatio] using mul_ne_zero hunit hfactorNonzero
      · intro hfalse
        cases hfalse
    have hjoint : ((z', y.2), pt') ∈ U := hjointOf p
    have hjoint' : ((z', y.2), pt') ∈ U' := hjointOf p'
    have hqmem : (y, v) ∈ V := by
      exact ⟨hOrd, by simpa [U] using hjoint⟩
    have hqmem' : (y, v) ∈ V' := by
      exact ⟨hOrd, by simpa [U'] using hjoint'⟩
    refine ⟨hqmem, hqmem', ?_⟩
    have hbase' := hbase p p' (z', y.2) pt' hpp hAmp'.le hstate' hparam'
      (fun t ht => (hSlots' t).le) hratio
    have hval : gdiff v = fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p
          (z', y.2) pt' -
        fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p' (z', y.2) pt' := rfl
    rw [hval]
    exact hbase'
  have hAnalyticf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := by
    intro v hv
    have hmem : (y, v) ∈ V := (hShiftFacts v hv).1
    have hanalytic := (hV.2 (y, v) hmem).comp
      (analyticAt_const.prod analyticAt_id)
    simpa [f, Function.comp_def] using hanalytic
  have hAnalyticf' : AnalyticOnNhd ℂ f' (Metric.ball 0 ρ) := by
    intro v hv
    have hmem : (y, v) ∈ V' := (hShiftFacts v hv).2.1
    have hanalytic := (hV'.2 (y, v) hmem).comp
      (analyticAt_const.prod analyticAt_id)
    simpa [f', Function.comp_def] using hanalytic
  have hAnalyticg : AnalyticOnNhd ℂ gdiff (Metric.ball 0 ρ) := by
    intro v hv
    exact (hAnalyticf v hv).sub (hAnalyticf' v hv)
  have hBound : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ,
      ‖gdiff v‖ ≤ M_b * (1 / 2) ^ fastGevreyDegree κ.gevrey p :=
    fun v hv => (hShiftFacts v hv).2.2
  have hjetBound := hjet gdiff ρ (M_b * (1 / 2) ^ fastGevreyDegree κ.gevrey p)
    hρ hAnalyticg hBound
  have hsub := mixedOutputJet_eqOn_sub C Metric.isOpen_ball hAnalyticf hAnalyticf' word
    (Metric.mem_ball_self hρ)
  have hvalue : fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p y -
      fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p' y =
      mixedOutputJet C gdiff word 0 := by
    rw [hsub]
    rfl
  rw [hvalue]
  calc ‖mixedOutputJet C gdiff word 0‖ ≤
        K₀ * (M_b * (1 / 2) ^ fastGevreyDegree κ.gevrey p) / ρ ^ word.length := hjetBound
    _ = K₀ * M_b / ρ ^ word.length * (1 / 2) ^ fastGevreyDegree κ.gevrey p := by ring

end Hilbert16.MixedLayers
