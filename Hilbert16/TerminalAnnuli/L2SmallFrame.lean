import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.L2CellBuild
import Hilbert16.TerminalAnnuli.L2Rates
/-!
# The bounded-slope tolerance from the analytic frame

All smallness conditions of the bounded-slope construction are monotone in
the factor radius, the factor bound and the profile count, which the frame
bounds uniformly. Hence one tolerance fixed from the frame and the two slope
thresholds serves every annulus fitting the frame.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

/-- The frame displacement constant. -/
def frameZ (F : TerminalAnalyticFrame) (cs Cs : ℝ) : ℝ :=
  Cs * (4 * F.analyticBound / F.room) * (2 * F.profileCountBound) * (2 / (l2Margin F cs / 2))

/-- The frame profile radius. -/
def frameRhoX (F : TerminalAnalyticFrame) : ℝ := F.room / (4 * Real.exp (frameBetaMax F))

/-- The frame large-amplitude target. -/
def frameBigTarget (F : TerminalAnalyticFrame) (cs Cs : ℝ) : ℝ :=
  min (frameRhoX F / 4) (((1 - 1 / 2) / 4) /
    ((2 * ((Cs + 2) * (2 * F.analyticBound)) / frameRhoX F) *
      ((F.profileCountBound : ℝ) * (2 / l2Margin F cs)) + 1))

/-- The bounded-slope tolerance. -/
def l2Eta (F : TerminalAnalyticFrame) (cs Cs : ℝ) : ℝ :=
  min (F.room / 4) (min ((l2Margin F cs / 2 / 2) / (frameBetaMax F * Cs + 1))
    (min (1 / (frameZ F cs Cs + 1))
      (frameBigTarget F cs Cs / (2 * Real.exp (frameBetaMax F)))))

theorem frameRhoX_pos (F : TerminalAnalyticFrame) : 0 < frameRhoX F :=
  div_pos F.room_positive (by positivity)

theorem frameZ_nonneg (F : TerminalAnalyticFrame) {cs Cs : ℝ} (hcs : 0 < cs) (hCs : 0 ≤ Cs) :
    0 ≤ frameZ F cs Cs := by
  unfold frameZ
  have := F.analyticBound_positive
  have := F.room_positive
  have := l2Margin_pos F hcs
  positivity

theorem frameBigTarget_pos (F : TerminalAnalyticFrame) {cs Cs : ℝ} (hcs : 0 < cs)
    (hCs : 0 ≤ Cs) : 0 < frameBigTarget F cs Cs := by
  unfold frameBigTarget
  have := frameRhoX_pos F
  have := F.analyticBound_positive
  have := l2Margin_pos F hcs
  refine lt_min (by positivity) (div_pos (by norm_num) ?_)
  positivity

theorem l2Eta_pos (F : TerminalAnalyticFrame) {cs Cs : ℝ} (hcs : 0 < cs) (hCs : 0 ≤ Cs) :
    0 < l2Eta F cs Cs := by
  unfold l2Eta
  have := l2Margin_pos F hcs
  have := frameBetaMax_pos F
  have := frameZ_nonneg F hcs hCs
  have := frameBigTarget_pos F hcs hCs
  refine lt_min (by linarith [F.room_positive]) (lt_min ?_ (lt_min ?_ ?_)) <;> positivity

/-- The frame tolerance gives all bounded-slope smallness conditions. -/
theorem l2_small_of_frame (F : TerminalAnalyticFrame) {cs Cs : ℝ} (hcs : 0 < cs)
    (hCs : 0 ≤ Cs) {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {ε : ℝ} (N : AnnulusForm P ε) (hfit : N.FitsFrame F) (hε : 0 < ε)
    (hη : ε ≤ l2Eta F cs Cs) : L2Small N F cs Cs := by
  have hcount : (N.profiles.count : ℝ) ≤ F.profileCountBound := by
    exact_mod_cast hfit.1.1
  have hbound : N.factor.field.bound ≤ F.analyticBound := hfit.2.1.2.1
  have hroom : F.room ≤ N.factor.radius := hfit.2.1.2.2
  have hB := N.factor.field.bound_positive
  have hρ := N.factor.radius_positive
  have hF0 := F.room_positive
  have hFB := F.analyticBound_positive
  have hm := l2Margin_pos F hcs
  have hβ := frameBetaMax_pos F
  have hη1 : ε ≤ F.room / 4 := le_trans hη (min_le_left _ _)
  have hη2 : ε ≤ (l2Margin F cs / 2 / 2) / (frameBetaMax F * Cs + 1) :=
    le_trans hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη3 : ε ≤ 1 / (frameZ F cs Cs + 1) :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hη4 : ε ≤ frameBigTarget F cs Cs / (2 * Real.exp (frameBetaMax F)) :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hZ0 := frameZ_nonneg F hcs hCs
  -- displacement constant of the annulus is below the frame constant times ε
  have hZle : l2Z N F cs Cs ≤ frameZ F cs Cs * ε := by
    unfold l2Z frameZ
    have h1 : 4 * N.factor.field.bound / N.factor.radius ≤ 4 * F.analyticBound / F.room := by
      rw [div_le_div_iff₀ hρ hF0]
      nlinarith
    have h2 : 2 * (N.profiles.count : ℝ) * ε ≤ 2 * (F.profileCountBound : ℝ) * ε := by
      nlinarith
    have hA : 0 ≤ 4 * N.factor.field.bound / N.factor.radius := by positivity
    have hA' : 0 ≤ 4 * F.analyticBound / F.room := by positivity
    have h3 : 0 ≤ 2 / (l2Margin F cs / 2) := by positivity
    have hn : 0 ≤ 2 * (N.profiles.count : ℝ) * ε := mul_nonneg (by positivity) hε.le
    have s1 : Cs * (4 * N.factor.field.bound / N.factor.radius) ≤
        Cs * (4 * F.analyticBound / F.room) := mul_le_mul_of_nonneg_left h1 hCs
    have s2 : Cs * (4 * N.factor.field.bound / N.factor.radius) * (2 * N.profiles.count * ε) ≤
        Cs * (4 * F.analyticBound / F.room) * (2 * F.profileCountBound * ε) :=
      mul_le_mul s1 h2 hn (mul_nonneg hCs hA')
    have this := mul_le_mul_of_nonneg_right s2 h3
    calc Cs * (4 * N.factor.field.bound / N.factor.radius) * (2 * N.profiles.count * ε) *
          (2 / (l2Margin F cs / 2))
        ≤ Cs * (4 * F.analyticBound / F.room) * (2 * F.profileCountBound * ε) *
          (2 / (l2Margin F cs / 2)) := this
      _ = Cs * (4 * F.analyticBound / F.room) * (2 * F.profileCountBound) *
          (2 / (l2Margin F cs / 2)) * ε := by ring
  have hZ1 : frameZ F cs Cs * ε ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hη3 hZ0
    have h' : frameZ F cs Cs * (1 / (frameZ F cs Cs + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    linarith
  have hexp : Real.exp (frameBetaMax F * l2Z N F cs Cs) ≤ Real.exp (frameBetaMax F) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (le_trans hZle hZ1) hβ.le
    linarith
  have hbig : l2Big N F cs Cs ≤ frameBigTarget F cs Cs := by
    unfold l2Big
    have h1 : 2 * ε * Real.exp (frameBetaMax F * l2Z N F cs Cs) ≤
        2 * ε * Real.exp (frameBetaMax F) :=
      mul_le_mul_of_nonneg_left hexp (by linarith)
    have h2 : 2 * ε * Real.exp (frameBetaMax F) ≤ frameBigTarget F cs Cs := by
      have hE : 0 < 2 * Real.exp (frameBetaMax F) := by positivity
      have := (le_div_iff₀ hE).mp hη4
      linarith
    linarith
  have hrhoX : frameRhoX F ≤ l2RhoX N F := by
    unfold frameRhoX l2RhoX
    exact div_le_div_of_nonneg_right hroom (by positivity)
  have hrhoXpos := frameRhoX_pos F
  refine ⟨hε, by linarith, ?_, ?_, ?_⟩
  · have hden : 0 < frameBetaMax F * Cs + 1 := by positivity
    have := (le_div_iff₀ hden).mp hη2
    nlinarith
  · exact le_trans hbig (le_trans (min_le_left _ _) (by linarith))
  · refine le_trans hbig (le_trans (min_le_right _ _) ?_)
    have hCs2 : 0 ≤ Cs + 2 := by linarith
    have hrN := lt_of_lt_of_le hrhoXpos hrhoX
    have hdenN : 0 < (2 * ((Cs + 2) * (2 * N.factor.field.bound)) / l2RhoX N F) *
        ((N.profiles.count : ℝ) * (2 / l2Margin F cs)) + 1 := by
      have : 0 ≤ (2 * ((Cs + 2) * (2 * N.factor.field.bound)) / l2RhoX N F) *
          ((N.profiles.count : ℝ) * (2 / l2Margin F cs)) := by positivity
      linarith
    apply div_le_div_of_nonneg_left (by norm_num) hdenN
    have hk : 0 ≤ (N.profiles.count : ℝ) * (2 / l2Margin F cs) := by positivity
    have hK : (N.profiles.count : ℝ) * (2 / l2Margin F cs) ≤
        (F.profileCountBound : ℝ) * (2 / l2Margin F cs) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    have hq1 : 2 * ((Cs + 2) * (2 * N.factor.field.bound)) / l2RhoX N F ≤
        2 * ((Cs + 2) * (2 * F.analyticBound)) / frameRhoX F := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le hrhoXpos hrhoX) hrhoXpos]
      have : 0 ≤ Cs + 2 := by linarith
      have h1 : 2 * ((Cs + 2) * (2 * N.factor.field.bound)) ≤
          2 * ((Cs + 2) * (2 * F.analyticBound)) := by nlinarith
      exact mul_le_mul h1 hrhoX hrhoXpos.le (by positivity)
    have hq0 : 0 ≤ 2 * ((Cs + 2) * (2 * N.factor.field.bound)) / l2RhoX N F := by
      have := lt_of_lt_of_le hrhoXpos hrhoX
      have : 0 ≤ Cs + 2 := by linarith
      positivity
    have := mul_le_mul hq1 hK hk (le_trans hq0 hq1)
    linarith

#print axioms l2_small_of_frame

end Hilbert16.TerminalAnnuli
