import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.CatalogPack
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L1Catalog
import Hilbert16.TerminalAnnuli.L2Catalog
import Hilbert16.TerminalAnnuli.L2CellBuild
import Hilbert16.TerminalAnnuli.L2SmallFrame
import Hilbert16.TerminalAnnuli.L3Catalog
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3TopData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.SwapData
import Hilbert16.TerminalAnnuli.SwapPiece
/-!
# Logarithmic annuli: the finite terminal catalog

A logarithmic annulus splits by its field-only amplitude into three
regimes: small amplitudes use the straightened small-slope letters, large
amplitudes use the same letters after exchanging clock and state, and the
amplitudes in between use the bounded-slope mixed letters. The thresholds
and the tolerance depend on the frame alone.

All letters are computed from a finite jointly analytic logarithmic chart
atlas of the piece and carry finite expression systems; these two inputs
are kept as explicit data (`LogLiteralInput`).
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A finite logarithmic chart atlas of the piece with finite expression
systems for every letter built over it, over its reversed clock, and over
the atlas with clock and state exchanged. -/
structure LogLiteralInput {ε : ℝ} (N : AnnulusForm P ε) where
  C : LogChartAtlas P
  lit2 : L2LiteralSystems C N
  lit2neg : L2LiteralSystems C.neg N
  lit3 : ∀ (hε : ε < N.factor.radius / 4) (hε0 : 0 ≤ ε), L3LiteralSystems C (formData N hε hε0)
  lit3neg : ∀ (hε : ε < N.factor.radius / 4) (hε0 : 0 ≤ ε),
    L3LiteralSystems C.neg (formData N hε hε0)
  lit1 : ∀ (hε : ε < N.factor.radius / 4) (hε0 : 0 ≤ ε)
    (hm : (formData N hε hε0).statePower = 1) (hc : (formData N hε hε0).clockPower = 0)
    (hε2 : ε ≤ 1 / 2) (hερ : ε < swapRadius (formData N hε hε0)),
    L3LiteralSystems (swapAtlas (hm := hm) (hc := hc) (hε := hε2) C 1 (Or.inl rfl))
      (swapData (formData N hε hε0) hm hc hε2 hερ)
  lit1neg : ∀ (hε : ε < N.factor.radius / 4) (hε0 : 0 ≤ ε)
    (hm : (formData N hε hε0).statePower = 1) (hc : (formData N hε hε0).clockPower = 0)
    (hε2 : ε ≤ 1 / 2) (hερ : ε < swapRadius (formData N hε hε0)),
    L3LiteralSystems (swapAtlas (hm := hm) (hc := hc) (hε := hε2) C 1 (Or.inl rfl)).neg
      (swapData (formData N hε hε0) hm hc hε2 hερ)

/-- The small-slope bound of the original data. -/
def logSl (F : TerminalAnalyticFrame) : ℝ := l3SlopeBound (frameQuarter F)

/-- The small-slope bound of the exchanged data. -/
def logSl' (F : TerminalAnalyticFrame) : ℝ := l3SlopeBound (swapFrame (frameQuarter F))

/-- The lower amplitude cut of the bounded-slope regime. -/
def logCs (F : TerminalAnalyticFrame) : ℝ := 2 / 3 * logSl F

/-- The upper amplitude cut of the bounded-slope regime. -/
def logCS (F : TerminalAnalyticFrame) : ℝ := 3 / (2 * logSl' F)

/-- The tolerance of logarithmic annuli fitting a frame. -/
def logEta (F : TerminalAnalyticFrame) : ℝ :=
  min (F.room / 8) (min (l3Eta (frameQuarter F)) (min (1 / 2)
    (min ((swapFrame (frameQuarter F)).room / 2) (min (l3Eta (swapFrame (frameQuarter F)) / 2)
      (l2Eta F (logCs F) (logCS F))))))

theorem logSl_pos (F : TerminalAnalyticFrame) : 0 < logSl F := l3SlopeBound_pos _

theorem logSl'_pos (F : TerminalAnalyticFrame) : 0 < logSl' F := l3SlopeBound_pos _

theorem logEta_pos (F : TerminalAnalyticFrame) : 0 < logEta F := by
  have h1 := F.room_positive
  have h2 := l3Eta_pos (frameQuarter F)
  have h3 := (swapFrame (frameQuarter F)).room_positive
  have h4 := l3Eta_pos (swapFrame (frameQuarter F))
  have h5 : 0 < logCs F := by unfold logCs; have := logSl_pos F; positivity
  have h6 : 0 ≤ logCS F := by unfold logCS; have := logSl'_pos F; positivity
  have h7 := l2Eta_pos F h5 h6
  unfold logEta
  refine lt_min (by positivity) (lt_min h2 (lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) h7))))

set_option maxHeartbeats 4000000 in
/-- Logarithmic annuli fitting a frame with small tolerance have finite
terminal catalogs, given a finite literal logarithmic chart input. -/
theorem log_annulus_catalog (F : TerminalAnalyticFrame) {ε : ℝ} (hε : 0 < ε)
    (hη : ε ≤ logEta F) (N : AnnulusForm P ε) (hfit : N.FitsFrame F)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (I : LogLiteralInput N) :
    Nonempty (TerminalPieceCatalog P) := by
  have hR := N.factor.radius_positive
  have hroom : F.room ≤ N.factor.radius := hfit.2.1.2.2
  have hη1 : ε ≤ F.room / 8 := le_trans hη (min_le_left _ _)
  have hη2 : ε ≤ l3Eta (frameQuarter F) :=
    le_trans hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη3 : ε ≤ 1 / 2 :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hη4 : ε ≤ (swapFrame (frameQuarter F)).room / 2 :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hη5 : ε ≤ l3Eta (swapFrame (frameQuarter F)) / 2 :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hη6 : ε ≤ l2Eta F (logCs F) (logCS F) :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
  have hε4 : ε < N.factor.radius / 4 := by
    have := F.room_positive
    linarith
  have hε0 : 0 ≤ ε := hε.le
  set ND := formData N hε4 hε0 with hND
  have hfitD : ND.FitsFrame (frameQuarter F) := formData_fits N hε4 hε0 F hfit
  have hmD : ND.statePower = 1 := hm
  have hcD : ND.clockPower = 0 := hc
  have h00 : ∀ j, ND.profiles.clockPower j = 0 → ND.profiles.statePower j ≠ 0 := fun j hj =>
    (ND.profiles.nonconstant j).resolve_left (fun h => h hj)
  -- small amplitudes
  have hsm3 := l3_small_of_frame (frameQuarter F) ND hfitD hε hη2
  obtain ⟨l3, h3⟩ := l3_regime_letters I.C ND (frameQuarter F) hfitD h00 hmD hcD
    hsm3.eps_radius hsm3 (I.lit3 hε4 hε0) (I.lit3neg hε4 hε0)
  -- large amplitudes
  have hρ : ε < swapRadius ND := by
    have hfitS := hfitD.2.1
    have hle : (swapFrame (frameQuarter F)).room ≤ swapRadius ND := by
      show min ((frameQuarter F).room / 4) ((frameQuarter F).room /
        (8 * (frameQuarter F).analyticBound)) ≤ swapRadius ND
      have hB := ND.factor.field.bound_positive
      unfold swapRadius
      refine min_le_min (by linarith [hfitS.2.2]) ?_
      exact div_le_div₀ (by linarith [ND.factor.radius_positive]) hfitS.2.2 (by positivity)
        (by linarith [hfitS.2.1])
    have := (swapFrame (frameQuarter F)).room_positive
    linarith
  obtain ⟨l1, h1⟩ := l1_regime_letters I.C ND (frameQuarter F) hfitD hmD hcD hε hη3 hρ
    (by linarith) (I.lit1 hε4 hε0 hmD hcD hη3 hρ) (I.lit1neg hε4 hε0 hmD hcD hη3 hρ)
  -- bounded amplitudes
  have hcs : 0 < logCs F := by unfold logCs; have := logSl_pos F; positivity
  have hCs : 0 ≤ logCS F := by unfold logCS; have := logSl'_pos F; positivity
  have hsm2 := l2_small_of_frame F hcs hCs N hfit hε hη6
  obtain ⟨l2, h2⟩ := l2_regime_letters I.C N F hfit hm hc (logCs F) (logCS F) hcs hsm2
    I.lit2 I.lit2neg
  refine catalog_of_covering (l3 ++ (l1 ++ l2)) (fun V curve start finish h => ?_)
  have hxs := h.admissible start (left_mem_Icc.mpr h.ordered.le)
  have hne : N.amplitude (A.parameter V) ≠ 0 := by
    have := N.amplitude_nonzero _ hxs
    rw [append_castAdd_param] at this
    exact this
  have hne' : ND.amplitude (A.parameter V) ≠ 0 := hne
  by_cases hsmall : |N.amplitude (A.parameter V)| * (3 / 2) ≤ logSl F
  · obtain ⟨L, hL, hrep⟩ := h3 V curve start finish h hne' hsmall
    exact ⟨L, List.mem_append_left _ hL, hrep⟩
  by_cases hlarge : |(N.amplitude (A.parameter V))⁻¹| * (3 / 2) ≤ logSl' F
  · obtain ⟨L, hL, hrep⟩ := h1 V curve start finish h hlarge
    exact ⟨L, List.mem_append_right _ (List.mem_append_left _ hL), hrep⟩
  have hapos : 0 < |N.amplitude (A.parameter V)| := abs_pos.mpr hne
  have hlo : logCs F ≤ |N.amplitude (A.parameter V)| := by
    unfold logCs
    push_neg at hsmall
    linarith
  have hhi : |N.amplitude (A.parameter V)| ≤ logCS F := by
    unfold logCS
    push_neg at hlarge
    rw [abs_inv] at hlarge
    have hs' := logSl'_pos F
    rw [le_div_iff₀ (by positivity)]
    have h4 : (|N.amplitude (A.parameter V)|)⁻¹ * |N.amplitude (A.parameter V)| = 1 :=
      inv_mul_cancel₀ hapos.ne'
    nlinarith
  obtain ⟨L, hL, hrep⟩ := h2 V curve start finish h hlo hhi
  exact ⟨L, List.mem_append_right _ (List.mem_append_right _ hL), hrep⟩

/-- The logarithmic annulus package, given finite literal logarithmic chart
inputs for every logarithmic annulus. -/
theorem terminal_logarithmic_annuli_of_literal
    (hB1 : ∀ (d a : ℕ) (A : PolynomialFieldFamily d a) (P : ScalarIdentityPiece A) (ε : ℝ)
      (N : AnnulusForm P ε), N.statePower = 1 → N.clockPower = 0 →
        Nonempty (LogLiteralInput N))
    (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : AnnulusForm P ε, N.FitsFrame F →
        N.statePower = 1 → N.clockPower = 0 → Nonempty (TerminalPieceCatalog P) := by
  refine ⟨logEta F, logEta_pos F, fun d a A P ε hε hη N hfit hm hc => ?_⟩
  obtain ⟨I⟩ := hB1 d a A P ε N hm hc
  exact log_annulus_catalog F hε hη N hfit hm hc I

#print axioms log_annulus_catalog
#print axioms terminal_logarithmic_annuli_of_literal

end Hilbert16.TerminalAnnuli
