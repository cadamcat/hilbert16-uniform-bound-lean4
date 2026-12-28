import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.GeneralSwap
import Hilbert16.PowerAnnuli.LevelCut
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.NearRootBox
import Hilbert16.PowerAnnuli.OrdinaryBall
import Hilbert16.PowerAnnuli.Pending.LevelCuts
import Hilbert16.PowerAnnuli.Pending.PositiveNotTinyHuge
import Hilbert16.PowerAnnuli.PieceCut
import Hilbert16.PowerAnnuli.PowerPresentations
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.PowerAnnuli.SwapNearRoot
import Hilbert16.PowerAnnuli.UnitDefinable
import Hilbert16.PowerAnnuli.UnitLog
import Hilbert16.PowerAnnuli.UnitSwap
import Hilbert16.Preparation.DefinableReciprocal
import Hilbert16.Preparation.DefinableReducedWritings
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.SwapData
/-!
# Cuts of the two normalized power annuli

The normalized annuli are cut at two levels of a subanalytic magnitude:

* the logarithmic-power annulus `Du = A T u F` at the levels `C < 2C` of the
  weight `w₀ = |A| T`: the parts `w₀ < C` and `C < w₀ < 2C` are bounded-weight
  pieces, the part `w₀ > 2C` is a large-weight piece;
* the power-swap annulus `DU = k T F` at the levels `2δ < 1/(2δ)` of the ratio
  `r = |k| T / U`: tiny, comparable and huge pieces; the huge piece is the
  tiny piece of the annulus with clock and state exchanged.

The weight and the ratio are definable when the amplitude is, continuous on
physical fibers, and change with the clock at fixed state, so the cuts are
dense in every fiber. Every actual subarc of a cut stays in one range, so no
crossing passage is needed.
Source: 10-terminal.tex:9-19, 378-555, 1135-1145.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint
open Hilbert16.TerminalAnnuli hiding LiteralChartPresentation

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Cuts of logarithmic-power annuli at two levels of the weight.
Source: 10-terminal.tex:418-555. -/
theorem unit_log_cuts (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        LiteralChartPresentation P → AmplitudeDefinable N → CutCatalogs P := by
  obtain ⟨η₁, hη₁, h₁⟩ := unit_log_bounded_cover F
  obtain ⟨η₂, hη₂, h₂⟩ := unit_log_large_cover F
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro d a A P ε hε hη N hfit hc hm L hA
  obtain ⟨C, hC, hlarge⟩ := h₂ hε (le_trans hη (min_le_right _ _)) N hfit hc hm L
  have hb := h₁ hε (le_trans hη (min_le_left _ _)) N hfit hc hm L C hC
  refine cutCatalogs_of_two_levels (logPowerWeight N) (weight_continuousOn N)
    (weight_definable hA) (weight_varies N) (c := C) (q := 2 * C) (by linarith) ?_ ?_ ?_
  · refine hb.mono fun V curve start finish hs h => ?_
    have h1 : weightAt N V (curve start) < C := h start (left_mem_Icc.mpr hs.ordered.le)
    have h2 : weightAt N V (curve finish) < C := h finish (right_mem_Icc.mpr hs.ordered.le)
    constructor <;> linarith
  · refine hb.mono fun V curve start finish hs h => ?_
    have h1 : weightAt N V (curve start) < 2 * C :=
      (h start (left_mem_Icc.mpr hs.ordered.le)).2
    have h2 : weightAt N V (curve finish) < 2 * C :=
      (h finish (right_mem_Icc.mpr hs.ordered.le)).2
    constructor <;> linarith
  · refine (hlarge C le_rfl).mono fun V curve start finish hs h => ?_
    have h1 : 2 * C < weightAt N V (curve start) := h start (left_mem_Icc.mpr hs.ordered.le)
    have h2 : 2 * C < weightAt N V (curve finish) := h finish (right_mem_Icc.mpr hs.ordered.le)
    constructor <;> linarith

/-- Cuts of power-swap annuli at two levels of the ratio `|k| T / U`.
Source: 10-terminal.tex:378-416. -/
theorem unit_swap_cuts (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 0 →
        LiteralChartPresentation P → AmplitudeDefinable N →
        (∃ ρ r : ℝ, F.room ≤ r ∧ OrdinaryBall N ρ r) → CutCatalogs P := by
  set Fs := dataSwapFrame F 1 with hFs
  obtain ⟨δ₁, hδ₁, htiny⟩ := unit_swap_tiny_cover F
  obtain ⟨δ₄, hδ₄, htinyS⟩ := unit_swap_tiny_cover Fs
  set δ := min (1 / 8) (min δ₁ δ₄) with hδd
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hδ₁ hδ₄)
  have d₀ : δ ≤ 1 / 8 := min_le_left _ _
  have d₁ : δ ≤ δ₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have d₄ : δ ≤ δ₄ := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨η₁, hη₁, h₁⟩ := htiny δ hδ d₁
  obtain ⟨ρ₀, hρ₀, hρ₁, η₃, hη₃, hnear⟩ := comparable_near_root_cover F
  obtain ⟨η₂, hη₂, hoff⟩ := comparable_off_root_cover F δ ρ₀ hδ hρ₀ hρ₁
  obtain ⟨η₅, hη₅, h₅⟩ := htinyS δ hδ d₄
  have hr := Fs.room_positive
  refine ⟨min (1 / 4) (min (Fs.room / 2) (min η₁ (min η₂ (min η₃ (η₅ / 2))))), ?_, ?_⟩
  · exact lt_min (by norm_num) (lt_min (by positivity) (lt_min hη₁ (lt_min hη₂
      (lt_min hη₃ (by positivity)))))
  intro d a A P ε hε hη N hfit hc hm L hA hball
  have e0 : ε ≤ 1 / 4 := le_trans hη (min_le_left _ _)
  have er : ε ≤ Fs.room / 2 := le_trans hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have e1 : ε ≤ η₁ := le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (min_le_left _ _)))
  have e2 : ε ≤ η₂ := le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _))))
  have e3 : ε ≤ η₃ := le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have e5 : ε ≤ η₅ / 2 := le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
  have hk : N.clockPower = ((1 : ℤ) : ℚ) := by rw [hc]; norm_num
  have hε2 : ε ≤ 1 / 2 := by linarith
  have hερ : ε < swapRadius N :=
    lt_of_lt_of_le (by linarith) (dataSwapFrame_room_le N F 1 hfit)
  have hSfit := dataSwap_fits N 1 hk hε2 hερ F hfit
  have hcS : (dataSwap N 1 hk hε2 hερ).clockPower = 1 := by
    show (((1 - N.statePower : ℤ)) : ℚ) = 1
    rw [hm]; norm_num
  have hmS : (dataSwap N 1 hk hε2 hερ).statePower = 0 := by
    show (1 : ℤ) - 1 = 0
    norm_num
  have c5 := h₅ (by positivity) (by linarith) (dataSwap N 1 hk hε2 hερ) hSfit hcS hmS
    (swapPresentation N hε2 L)
  have chuge := coversClass_of_region_eq (P := P) (Q := dataSwapPiece N hε2) rfl
    (c' := fun V curve start finish =>
      hugeClass δ (ratioAt N V (curve start)) (ratioAt N V (curve finish)))
    (fun V curve start finish hs h => by
      have hx := hs.admissible start (left_mem_Icc.mpr hs.ordered.le)
      have hy := hs.admissible finish (right_mem_Icc.mpr hs.ordered.le)
      show tinyClass δ (ratioAt (dataSwap N 1 hk hε2 hερ) V (curve start))
        (ratioAt (dataSwap N 1 hk hε2 hερ) V (curve finish))
      rw [ratioAt, ratioAt, ratio_dataSwap N hk hε2 hερ _ hx, ratio_dataSwap N hk hε2 hερ _ hy]
      exact huge_inv_tiny hδ (swapRatio_pos N _ hx) (swapRatio_pos N _ hy) h) c5
  -- the levels `2δ < e^{-ρ₀} < e^{ρ₀} < 1/(2δ)`
  have hE1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hl1 : 2 * δ < Real.exp (-ρ₀) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-ρ₀) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) hE1
    linarith
  have hl2 : Real.exp (-ρ₀) < Real.exp ρ₀ := Real.exp_lt_exp.mpr (by linarith)
  have hl3 : Real.exp ρ₀ < 1 / (2 * δ) := by
    have h1 : Real.exp ρ₀ ≤ Real.exp 1 := Real.exp_le_exp.mpr hρ₁
    have h2 : (4 : ℝ) ≤ 1 / (2 * δ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  set c : Fin 4 → ℝ := ![2 * δ, Real.exp (-ρ₀), Real.exp ρ₀, 1 / (2 * δ)] with hcd
  have hmono : StrictMono c := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i
    · exact hl1
    · exact hl2
    · exact hl3
  have hR : ∀ x ∈ P.region, 0 < swapRatio N x := fun x hx => swapRatio_pos N x hx
  refine cutCatalogs_of_levels (swapRatio N) (ratio_continuousOn N) (ratio_definable hA)
    (ratio_varies N) c hmono fun l => ?_
  fin_cases l
  · -- tiny
    refine (h₁ hε e1 N hfit hc hm L).mono fun V curve start finish hs h => ?_
    have h1 : ratioAt N V (curve start) < 2 * δ :=
      (h start (left_mem_Icc.mpr hs.ordered.le)).2 0 (Nat.zero_le _)
    have h2 : ratioAt N V (curve finish) < 2 * δ :=
      (h finish (right_mem_Icc.mpr hs.ordered.le)).2 0 (Nat.zero_le _)
    exact max_le h1.le h2.le
  · -- comparable, below the root
    refine (hoff hε e2 N hfit hc hm L).mono fun V curve start finish hs h t ht => ?_
    have ha : 2 * δ < swapRatio N (Fin.append (A.parameter V) (planeCoordinates (curve t))) :=
      (h t ht).1 0 (by decide)
    have hb : swapRatio N (Fin.append (A.parameter V) (planeCoordinates (curve t))) <
        Real.exp (-ρ₀) := (h t ht).2 1 (by decide)
    have hpos := hR _ (hs.admissible t ht)
    have hexp : Real.exp (-ρ₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1d : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    refine ⟨by linarith, by linarith, ?_⟩
    have hlog : Real.log (swapRatio N (Fin.append (A.parameter V) (planeCoordinates (curve t)))) <
        -ρ₀ := by
      rw [Real.log_lt_iff_lt_exp hpos]; exact hb
    rw [abs_of_neg (by linarith)]
    linarith
  · -- near the root
    refine (hnear hε e3 N hfit hc hm L hA hball).mono fun V curve start finish hs h t ht => ?_
    have ha : Real.exp (-ρ₀) <
        swapRatio N (Fin.append (A.parameter V) (planeCoordinates (curve t))) :=
      (h t ht).1 1 (by decide)
    have hb : swapRatio N (Fin.append (A.parameter V) (planeCoordinates (curve t))) <
        Real.exp ρ₀ := (h t ht).2 2 (by decide)
    have hpos := hR _ (hs.admissible t ht)
    show |Real.log (swapRatio N (Fin.append (A.parameter V) (planeCoordinates (curve t))))| < ρ₀
    rw [abs_lt]
    constructor
    · rw [Real.lt_log_iff_exp_lt hpos]; exact ha
    · rw [Real.log_lt_iff_lt_exp hpos]; exact hb
  · -- comparable, above the root
    refine (hoff hε e2 N hfit hc hm L).mono fun V curve start finish hs h t ht => ?_
    have ha : Real.exp ρ₀ <
        swapRatio N (Fin.append (A.parameter V) (planeCoordinates (curve t))) :=
      (h t ht).1 2 (by decide)
    have hb : swapRatio N (Fin.append (A.parameter V) (planeCoordinates (curve t))) <
        1 / (2 * δ) := (h t ht).2 3 (by decide)
    have hexp : 1 ≤ Real.exp ρ₀ := Real.one_le_exp hρ₀.le
    have hpos := hR _ (hs.admissible t ht)
    have h2d : 1 / (2 * δ) ≤ 1 / δ := one_div_le_one_div_of_le hδ (by linarith)
    have hδ1 : δ ≤ 1 := by linarith
    refine ⟨by linarith, by linarith, ?_⟩
    have hlog : ρ₀ <
        Real.log (swapRatio N (Fin.append (A.parameter V) (planeCoordinates (curve t)))) := by
      rw [Real.lt_log_iff_exp_lt hpos]; exact ha
    rw [abs_of_pos (by linarith)]
    exact hlog.le
  · -- huge
    refine chuge.mono fun V curve start finish hs h => ?_
    have h1 : 1 / (2 * δ) < ratioAt N V (curve start) :=
      (h start (left_mem_Icc.mpr hs.ordered.le)).1 3 (by decide)
    have h2 : 1 / (2 * δ) < ratioAt N V (curve finish) :=
      (h finish (right_mem_Icc.mpr hs.ordered.le)).1 3 (by decide)
    exact le_min h1.le h2.le

end Hilbert16.PowerAnnuli
