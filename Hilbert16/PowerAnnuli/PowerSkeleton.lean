import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceSplit
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.PowerAnnuli.ClockPowerChange
import Hilbert16.PowerAnnuli.GeneralSwap
import Hilbert16.PowerAnnuli.OrdinaryBall
import Hilbert16.PowerAnnuli.Pending.DataSwapBall
import Hilbert16.PowerAnnuli.Pending.FormDataBallRoom
import Hilbert16.PowerAnnuli.PieceCut
import Hilbert16.PowerAnnuli.PowerPresentations
import Hilbert16.PowerAnnuli.UnitCuts
import Hilbert16.PowerAnnuli.UnitDefinable
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.SwapData
/-!
# Skeleton for the terminal power-annulus package

Every annulus with a nonzero power exponent is reduced, on the same region,
to one of the two normalized annuli of `UnitCovers`:

* two nonzero exponents (`m ≠ 1`, `λ ≠ 0`): normalize the clock to `τ^λ`,
  exchange clock and state, and normalize the new clock `u^(1-m)`; the result
  is the power-swap annulus `DU = k T F`;
* `m = 1`, `λ ≠ 0`: normalize the clock to `τ^λ`; the result is the
  logarithmic-power annulus `Du = A T u F`;
* `m ≠ 1`, `λ = 0`: exchange clock and state (inverting the transverse field)
  and normalize the new clock `u^(1-m)`; the result is again the
  logarithmic-power annulus.

Cut catalogs depend only on the region, the literal chart presentation and
the definability of the amplitude are transported along each coordinate
change, and the cuts of the normalized annulus give a terminal split of the
original one. The amplitude is definable on the region; the subanalytic cuts
are level sets of magnitudes built from it and the chart.
Source: 10-terminal.tex:362-428.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint 
open Hilbert16.TerminalAnnuli hiding LiteralChartPresentation

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Two nonzero exponents: reduction to the power-swap annulus.
Source: 10-terminal.tex:378-416. -/
theorem power_cover_P1 (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusForm P ε, N.FitsFrame F → N.statePower ≠ 1 → N.clockPower ≠ 0 →
        LiteralChartPresentation P →
        Preparation.GloballySubanalyticOn P.region
          (fun x => N.amplitude (fun j => x (Fin.castAdd 2 j))) → CutCatalogs P := by
  set Fa := clockNormFrame (normFrame (frameQuarter F)) with hFa
  set Fb := dataSwapFrame Fa 1 with hFb
  obtain ⟨η1, hη1, h1⟩ := unit_swap_cuts (clockNormFrame Fb)
  have hr := Fb.room_positive
  have hR := F.room_positive
  refine ⟨min (F.room / 8) (min (1 / 4) (min (Fb.room / 2) (η1 / 2))),
    lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), ?_⟩
  intro d a A P ε hε hη N hfit hm hc L hA
  have hε8 : ε ≤ F.room / 8 := le_trans hη (min_le_left _ _)
  have hε14 : ε ≤ 1 / 4 := le_trans hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεr : ε ≤ Fb.room / 2 :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεη : ε ≤ η1 / 2 :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hRad : F.room ≤ N.factor.radius := hfit.2.1.2.2
  have hε4 : ε < N.factor.radius / 4 := by linarith
  set D := normalizeData (formData N hε4 hε.le) with hDd
  have hDfit : D.FitsFrame (normFrame (frameQuarter F)) :=
    normalizeData_fits _ _ (formData_fits N hε4 hε.le F hfit)
  have hc' : D.clockPower ≠ 0 := hc
  have hD1fit := clockNormData_fits D hc' _ hDfit
  have hk : (clockNormData D hc').clockPower = ((1 : ℤ) : ℚ) := by
    show (1 : ℚ) = ((1 : ℤ) : ℚ)
    norm_num
  have hε2 : ε ≤ 1 / 2 := by linarith
  have hερ : ε < swapRadius (clockNormData D hc') :=
    lt_of_lt_of_le (by linarith) (dataSwapFrame_room_le _ Fa 1 hD1fit)
  have hSfit := dataSwap_fits (clockNormData D hc') 1 hk hε2 hερ Fa hD1fit
  have hcS : (dataSwap (clockNormData D hc') 1 hk hε2 hερ).clockPower ≠ 0 := by
    show (((1 - N.statePower : ℤ)) : ℚ) ≠ 0
    rw [Int.cast_ne_zero, sub_ne_zero]
    exact fun h => hm h.symm
  have hTfit := clockNormData_fits _ hcS _ hSfit
  -- the ordinary-ball room survives normalization, clock changes and the exchange
  have hball := ((((formData_ballRoom N hε4 hε.le).normalize).clockNorm hc').dataSwap 1 hk hε2
    hερ).clockNorm hcS
  have hK : N.factor.field.bound ≤ F.analyticBound := hfit.2.1.2.1
  have hK0 := N.factor.field.bound_positive
  have hroom : (clockNormFrame Fb).room ≤ min (N.factor.radius / 4 / 4)
      (N.factor.radius / 4 / (8 * (clockNormData D hc').factor.field.bound)) := by
    show min (F.room / 4 / 4) (F.room / 4 / (8 * (2 * F.analyticBound + 1))) ≤
      min (N.factor.radius / 4 / 4) (N.factor.radius / 4 / (8 * (2 * N.factor.field.bound + 1)))
    refine min_le_min (by linarith) ?_
    have hKF := F.analyticBound_positive
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : F.room / 4 * (8 * (2 * N.factor.field.bound + 1)) ≤
        F.room / 4 * (8 * (2 * F.analyticBound + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h2 : F.room / 4 * (8 * (2 * F.analyticBound + 1)) ≤
        N.factor.radius / 4 * (8 * (2 * F.analyticBound + 1)) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
    linarith
  have hT := h1 (by positivity) (by linarith)
    (clockNormData (dataSwap (clockNormData D hc') 1 hk hε2 hερ) hcS)
    hTfit rfl (by show (1 : ℤ) - 1 = 0; norm_num)
    (powClockPresentation hcS (swapPresentation _ hε2 (powClockPresentation hc' L)))
    ((((show AmplitudeDefinable D from hA).clockNorm hc').swap 1 hk hε2
      hερ).clockNorm hcS)
    ⟨_, _, hroom, hball⟩
  refine CutCatalogs.of_region_eq ?_ hT
  rfl

/-- State power one and nonzero time power: reduction to the logarithmic-power
annulus. Source: 10-terminal.tex:418-422. -/
theorem power_cover_P2 (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusForm P ε, N.FitsFrame F → N.statePower = 1 → N.clockPower ≠ 0 →
        LiteralChartPresentation P →
        Preparation.GloballySubanalyticOn P.region
          (fun x => N.amplitude (fun j => x (Fin.castAdd 2 j))) → CutCatalogs P := by
  obtain ⟨η2, hη2, h2⟩ := unit_log_cuts (clockNormFrame (frameQuarter F))
  have hR := F.room_positive
  refine ⟨min (F.room / 8) η2, lt_min (by positivity) hη2, ?_⟩
  intro d a A P ε hε hη N hfit hm hc L hA
  have hε8 : ε ≤ F.room / 8 := le_trans hη (min_le_left _ _)
  have hRad : F.room ≤ N.factor.radius := hfit.2.1.2.2
  have hε4 : ε < N.factor.radius / 4 := by linarith
  have hDfit := formData_fits N hε4 hε.le F hfit
  have hc' : (formData N hε4 hε.le).clockPower ≠ 0 := hc
  have hnfit := clockNormData_fits (formData N hε4 hε.le) hc' _ hDfit
  exact CutCatalogs.of_region_eq (Q := powClockPiece (P := P) hc') rfl
    (h2 hε (le_trans hη (min_le_right _ _)) (clockNormData (formData N hε4 hε.le) hc')
      hnfit rfl hm (powClockPresentation hc' L)
      ((show AmplitudeDefinable (formData N hε4 hε.le) from hA).clockNorm hc'))

/-- Nonlinear state power and zero time power: exchange clock and state, then
reduce to the logarithmic-power annulus. Source: 10-terminal.tex:424-428. -/
theorem power_cover_P3 (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusForm P ε, N.FitsFrame F → N.statePower ≠ 1 → N.clockPower = 0 →
        LiteralChartPresentation P →
        Preparation.GloballySubanalyticOn P.region
          (fun x => N.amplitude (fun j => x (Fin.castAdd 2 j))) → CutCatalogs P := by
  set Fs := dataSwapFrame (frameQuarter F) 0 with hFs
  obtain ⟨η3, hη3, h3⟩ := unit_log_cuts (clockNormFrame Fs)
  have hr := Fs.room_positive
  have hR := F.room_positive
  refine ⟨min (F.room / 8) (min (1 / 4) (min (Fs.room / 2) (η3 / 2))),
    lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), ?_⟩
  intro d a A P ε hε hη N hfit hm hc L hA
  have hε8 : ε ≤ F.room / 8 := le_trans hη (min_le_left _ _)
  have hε14 : ε ≤ 1 / 4 := le_trans hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεr : ε ≤ Fs.room / 2 :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεη : ε ≤ η3 / 2 :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hRad : F.room ≤ N.factor.radius := hfit.2.1.2.2
  have hε4 : ε < N.factor.radius / 4 := by linarith
  have hDfit := formData_fits N hε4 hε.le F hfit
  have hk : (formData N hε4 hε.le).clockPower = ((0 : ℤ) : ℚ) := by
    show N.clockPower = ((0 : ℤ) : ℚ)
    rw [hc]; norm_num
  have hε2 : ε ≤ 1 / 2 := by linarith
  have hερ : ε < swapRadius (formData N hε4 hε.le) :=
    lt_of_lt_of_le (by linarith) (dataSwapFrame_room_le _ (frameQuarter F) 0 hDfit)
  have hSfit := dataSwap_fits (formData N hε4 hε.le) 0 hk hε2 hερ (frameQuarter F) hDfit
  have hcS : (dataSwap (formData N hε4 hε.le) 0 hk hε2 hερ).clockPower ≠ 0 := by
    show (((1 - N.statePower : ℤ)) : ℚ) ≠ 0
    rw [Int.cast_ne_zero, sub_ne_zero]
    exact fun h => hm h.symm
  have hTfit := clockNormData_fits _ hcS _ hSfit
  have hT := h3 (by positivity) (by linarith)
    (clockNormData (dataSwap (formData N hε4 hε.le) 0 hk hε2 hερ) hcS)
    hTfit rfl (by show (1 : ℤ) - 0 = 1; norm_num)
    (powClockPresentation hcS (swapPresentation _ hε2 L))
    (((show AmplitudeDefinable (formData N hε4 hε.le) from hA).swap 0 hk hε2 hερ).clockNorm hcS)
  refine CutCatalogs.of_region_eq ?_ hT
  rfl

end Hilbert16.PowerAnnuli

namespace Hilbert16.Blueprint.Packages

/-- Nonlinear state powers or nonzero time powers give the power-swap,
comparable-power, bounded-action and additive annular alternatives.
Source: 10-terminal.tex:365-555. -/
theorem terminal_power_annuli_proof (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : AnnulusForm P ε, N.FitsFrame F →
        Preparation.GloballySubanalyticOn P.region
          (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i))) →
        (N.statePower ≠ 1 ∨ N.clockPower ≠ 0) →
        P.HasLiteralChartAtlas → Nonempty (TerminalPieceSplit P ε) := by
  obtain ⟨η1, hη1, h1⟩ := Hilbert16.PowerAnnuli.power_cover_P1 F
  obtain ⟨η2, hη2, h2⟩ := Hilbert16.PowerAnnuli.power_cover_P2 F
  obtain ⟨η3, hη3, h3⟩ := Hilbert16.PowerAnnuli.power_cover_P3 F
  refine ⟨min η1 (min η2 η3), lt_min hη1 (lt_min hη2 hη3),
    fun d a A P ε hε hη N hfit hA hcase hchart => ?_⟩
  obtain ⟨L⟩ := hchart
  refine Hilbert16.PowerAnnuli.split_of_cutCatalogs N ?_
  have e1 : ε ≤ η1 := le_trans hη (min_le_left _ _)
  have e2 : ε ≤ η2 := le_trans hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have e3 : ε ≤ η3 := le_trans hη (le_trans (min_le_right _ _) (min_le_right _ _))
  by_cases hm : N.statePower = 1
  · exact h2 hε e2 N hfit hm (hcase.resolve_left (not_not.mpr hm)) L hA
  · by_cases hc : N.clockPower = 0
    · exact h3 hε e3 N hfit hm hc L hA
    · exact h1 hε e1 N hfit hm hc L hA

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.PowerAnnuli.power_cover_P1
#print axioms Hilbert16.PowerAnnuli.power_cover_P2
#print axioms Hilbert16.PowerAnnuli.power_cover_P3
#print axioms Hilbert16.Blueprint.Packages.terminal_power_annuli_proof
