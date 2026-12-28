import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.BallGeometry
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ChargeJetCalculus
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClockCone
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.LowChargeJets
import Hilbert16.MixedLayers.Rooms
/-! # Uniform small balls inside the comparable tail domains -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Strong detuning and polynomial clock bounds put one fixed ball inside the
original passage domain, the value-tail cone and a common charge-jet domain. -/
theorem exists_tail_ball {S : MixedSpec} (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (P : MixedComparablePassage G c₀) (σ : ℕ) (T δb τ : ℝ) (hδb : 0 < δb) (hτ : 0 < τ) :
    ∃ r L₀ δ : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < δ ∧ 1 ≤ L₀ ∧
      ∀ q : (ℂ × ℂ) × MixedCoefficientPoint S,
        q.2 ∈ mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
          (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) →
        L₀ ≤ q.1.1.re → ‖q.1.1‖ ≤ q.1.1.re ^ σ →
        ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ * q.1.1.re →
        ∃ Hb : ℝ, 1 ≤ Hb ∧ ∀ z ∈ Metric.ball q r,
          z ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
            mixedCoefficientBox S (3 / 2 * (mixedTreeSize G).amplitude)
              (3 / 2 * (mixedTreeSize G).inputRadius) (3 / 2 * (mixedTreeSize G).parameterRadius) ∧
          T ≤ z.1.1.re ∧ ‖z.1.1‖ ≤ z.1.1.re ^ (σ + 1) ∧
          ‖z.1.2 - (c₀ : ℂ) * z.1.1‖ ≤ δb * z.1.1.re ∧
          z ∈ chargeJetDomain G c₀ Hb τ ∧ |z.1.1.re - q.1.1.re| ≤ 1 := by
  obtain ⟨r,hr,hr1,hbox⟩ := exists_coefficient_ball_radius G
  obtain ⟨Rd,δd,hRd,hδd,hdom⟩ := polynomial_cone_in_domain c₀ P.threshold P.slope P.ratioRadius
    P.slope_positive P.ratioRadius_positive (σ + 1)
  let δw := min δb δd
  have hδw : 0 < δw := lt_min hδb hδd
  let c := 1 + c₀
  have hc : 0 < c := by dsimp [c]; linarith
  let δ := min (δw / 4) (τ / 32)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let L₀ := max ((2 : ℝ) ^ (σ + 2)) (max (2 * T) (max (2 * Rd)
    (max (8 * c / δw) (32 * (c + 1) / τ))))
  have hL₀ : 1 ≤ L₀ := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_max_left _ _)
  refine ⟨r,L₀,δ,hr,hr1,hδ,hL₀,fun q hq hL hp hH => ?_⟩
  let Hb := ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ + c + 1
  have hHb : 1 ≤ Hb := by dsimp [Hb]; linarith [norm_nonneg (q.1.2 - (c₀ : ℂ) * q.1.1)]
  have hHbpos : 0 < Hb := by linarith
  have htpos : 0 < q.1.1.re := lt_of_lt_of_le zero_lt_one (hL₀.trans hL)
  have htPoly : (2 : ℝ) ^ (σ + 2) ≤ q.1.1.re := (le_max_left _ _).trans hL
  have htT : 2 * T ≤ q.1.1.re := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have htrest : max (2 * Rd) (max (8 * c / δw) (32 * (c + 1) / τ)) ≤ q.1.1.re :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have htRd : 2 * Rd ≤ q.1.1.re := (le_max_left _ _).trans htrest
  have htlast : max (8 * c / δw) (32 * (c + 1) / τ) ≤ q.1.1.re := (le_max_right _ _).trans htrest
  have htCone : 8 * c ≤ q.1.1.re * δw :=
    (div_le_iff₀ hδw).mp ((le_max_left _ _).trans htlast)
  have htJet : 32 * (c + 1) ≤ q.1.1.re * τ :=
    (div_le_iff₀ hτ).mp ((le_max_right _ _).trans htlast)
  have hHcone : ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ (δw / 4) * q.1.1.re :=
    hH.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) htpos.le)
  have hHjet : ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ (τ / 32) * q.1.1.re :=
    hH.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) htpos.le)
  refine ⟨Hb,hHb,fun z hz => ?_⟩
  obtain ⟨hdL,hdW,hdRe,hHz⟩ := clock_ball_estimates hc₀.le hr1 z q hz
  obtain ⟨hhalf,hp'⟩ := polynomial_clock_perturbation σ q.1.1 z.1.1 htPoly hp hdL
  have htz : 0 < z.1.1.re := by linarith
  have hzw : ‖z.1.2 - (c₀ : ℂ) * z.1.1‖ ≤ δw * z.1.1.re := by
    change ‖z.1.2 - (c₀ : ℂ) * z.1.1‖ ≤ ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ + c at hHz
    nlinarith [mul_le_mul_of_nonneg_left hhalf hδw.le]
  have hzbox := hbox q hq z hz
  have hz4 : z.2 ∈ coefficientBox4 G := by
    have ha := (mixedTreeSize G).amplitude_positive
    have hi := (mixedTreeSize G).input_positive
    have hp := (mixedTreeSize G).parameter_positive
    exact ⟨by linarith [hzbox.1],by linarith [hzbox.2.1],by linarith [hzbox.2.2.1],by linarith [hzbox.2.2.2]⟩
  have hzHb : ‖z.1.2 - (c₀ : ℂ) * z.1.1‖ < Hb := by
    dsimp [Hb,c]
    linarith
  have hsmall : 4 * Hb < z.1.1.re * τ := by
    dsimp [Hb]
    nlinarith [mul_le_mul_of_nonneg_right hhalf hτ.le,mul_pos htpos hτ]
  have hzJet : z ∈ chargeJetDomain G c₀ Hb τ := by
    refine ⟨hz4,hzHb,?_⟩
    rw [div_lt_iff₀ (div_pos hτ hHbpos),← mul_div_assoc,lt_div_iff₀ hHbpos]
    exact hsmall
  refine ⟨⟨hdom z.1.1 z.1.2 (by linarith) hp'
    (hzw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) htz.le)),hzbox⟩,
    by linarith,hp',hzw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) htz.le),hzJet,hdRe⟩

end Hilbert16.MixedLayers.MixedChargeExpansion
