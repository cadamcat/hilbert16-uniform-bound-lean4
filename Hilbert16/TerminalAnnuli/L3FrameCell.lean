import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3Inverse
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3ShiftDeriv
/-!
# Straightening cells of an annulus fitting a frame

At a real ordinary center of an annulus fitting a frame, the straightening
cell uses the zero-clock profiles as slow set, the frame denominator and the
frame state bound. Its radii dominate the frame radii, so frame-small
profiles are path-small for the cell and the frame slow cut keeps the
straightened atlas regular. Together with an index-only one-rate datum this
gives the cell data of the straightened letters.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The zero-clock profiles. -/
def zeroClock {ε : ℝ} (N : AnnulusData P ε) : Finset (Fin N.profiles.count) :=
  Finset.univ.filter fun j => N.profiles.clockPower j = 0

/-- The integer slow weights of an annulus fitting a frame. -/
def frameWs {ε : ℝ} (N : AnnulusData P ε) (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (s : Fin (zeroClock N).card) : ℤ :=
  Classical.choose (exists_int_over (frameDen F) (frameDen_pos F)
    (N.profiles.statePower ((zeroClock N).orderIsoOfFin rfl s).1)
    (den_dvd_frameDen F _ (hfit.1.2 _)))

theorem frameWs_spec {ε : ℝ} (N : AnnulusData P ε) (F : TerminalAnalyticFrame)
    (hfit : N.FitsFrame F) (s : Fin (zeroClock N).card) :
    ((N.profiles.statePower ((zeroClock N).orderIsoOfFin rfl s).1 : ℚ) : ℝ) =
      slowBeta (zeroClock N) (frameDen F) (frameWs N F hfit) s :=
  (Classical.choose_spec (exists_int_over (frameDen F) (frameDen_pos F)
    (N.profiles.statePower ((zeroClock N).orderIsoOfFin rfl s).1)
    (den_dvd_frameDen F _ (hfit.1.2 _)))).symm

/-- The factor of annulus data as a scalar factor centered at a real
ordinary center with room. -/
def localFactor {ε : ℝ} (N : AnnulusData P ε) (q : Space N.factor.ordinaryCount)
    (hq : ball (cellCenter (r := N.profiles.count) q) N.factor.radius ⊆ N.factor.field.domain) :
    ScalarFactor a N.profiles.count where
  ordinaryCount := N.factor.ordinaryCount
  ordinary := N.factor.ordinary
  center := cellCenter (r := N.profiles.count) q
  radius := N.factor.radius / 2
  radius_positive := by have := N.factor.radius_positive; positivity
  field := N.factor.field
  larger_room := by
    have e : 2 * (N.factor.radius / 2) = N.factor.radius := by ring
    rw [e]; exact hq

theorem localFactor_center {ε : ℝ} (N : AnnulusData P ε) (q : Space N.factor.ordinaryCount)
    (hq : ball (cellCenter (r := N.profiles.count) q) N.factor.radius ⊆ N.factor.field.domain) :
    dist (cellCenter (r := N.profiles.count) q) (localFactor N q hq).center ≤
      3 * (localFactor N q hq).radius / 2 := by
  show dist (cellCenter (r := N.profiles.count) q) (cellCenter (r := N.profiles.count) q) ≤
    3 * (N.factor.radius / 2) / 2
  rw [dist_self]
  have := N.factor.radius_positive
  positivity

/-- The straightening cell of an annulus fitting a frame. -/
def l3FrameCell {ε : ℝ} (N : AnnulusData P ε) (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (q : Space N.factor.ordinaryCount)
    (hq : ball (cellCenter (r := N.profiles.count) q) N.factor.radius ⊆ N.factor.field.domain)
    (hnorm : N.factor.field.realValue (Fin.append (Fin.append q (0 : Space N.profiles.count))
      (fun _ : Fin 1 => (0 : ℝ))) = 1) :
    L3Setup N.factor.ordinaryCount N.profiles.count (zeroClock N) :=
  l3CellOf (localFactor N q hq) q (localFactor_center N q hq) hnorm (zeroClock N) (frameDen F) (frameDen_pos F) (frameWs N F hfit)
    (fun j => ((N.profiles.statePower j : ℚ) : ℝ)) (frameWs_spec N F hfit) (frameBetaMax F)
    (frameBetaMax_pos F).le (l2_beta_boundD N F hfit)

section Bounds

variable {ε : ℝ} (N : AnnulusData P ε) (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
  (q : Space N.factor.ordinaryCount)
  (hq : ball (cellCenter (r := N.profiles.count) q) N.factor.radius ⊆ N.factor.field.domain)
  (hnorm : N.factor.field.realValue (Fin.append (Fin.append q (0 : Space N.profiles.count))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)

theorem l3FrameCell_delta : frameDelta F ≤ (l3FrameCell N F hfit q hq hnorm).δ := by
  have hR := hfit.2.1.2.2
  have hB := hfit.2.1.2.1
  have hBp := N.factor.field.bound_positive
  have hroom := F.room_positive
  show min (F.room / 16) (F.room / (256 * F.analyticBound)) ≤
    min ((N.factor.radius / 2 / 4) / 2) ((N.factor.radius / 2 / 4) / (32 * N.factor.field.bound))
  refine min_le_min (by linarith) ?_
  rw [div_div, div_div, show 2 * (4 * (32 * N.factor.field.bound)) =
    256 * N.factor.field.bound by ring]
  exact div_le_div₀ (by linarith) hR (by positivity) (by linarith)

theorem l3FrameCell_r0 : frameR0 F ≤ (l3FrameCell N F hfit q hq hnorm).r0 := by
  have hδ := l3FrameCell_delta N F hfit q hq hnorm
  have hδF := frameDelta_pos F
  have hD : (0 : ℝ) < frameDen F := by exact_mod_cast frameDen_pos F
  have hβ := frameBetaMax_pos F
  show diagExpRadius (frameDelta F) (2 * π * frameDen F) (4 * (2 * π * frameDen F) / frameDelta F)
      (frameBetaMax F) ≤ diagExpRadius (l3FrameCell N F hfit q hq hnorm).δ
      (2 * π * frameDen F) (4 * (2 * π * frameDen F) / (l3FrameCell N F hfit q hq hnorm).δ)
      (frameBetaMax F)
  unfold diagExpRadius
  refine mul_le_mul_of_nonneg_left (min_le_min (by linarith) ?_) (Real.exp_pos _).le
  have hpos : 0 ≤ frameBetaMax F * (4 * (2 * π * frameDen F) / frameDelta F) :=
    mul_nonneg hβ.le (div_nonneg (by positivity) hδF.le)
  have hpos' : 0 ≤ frameBetaMax F *
      (4 * (2 * π * frameDen F) / (l3FrameCell N F hfit q hq hnorm).δ) :=
    mul_nonneg hβ.le (div_nonneg (by positivity) (by linarith))
  apply one_div_le_one_div_of_le (by linarith)
  have : 4 * (2 * π * frameDen F) / (l3FrameCell N F hfit q hq hnorm).δ ≤
      4 * (2 * π * frameDen F) / frameDelta F :=
    div_le_div_of_nonneg_left (by positivity) hδF hδ
  nlinarith

theorem l3FrameCell_rF : frameRF F ≤ (l3FrameCell N F hfit q hq hnorm).rF := by
  have hδ := l3FrameCell_delta N F hfit q hq hnorm
  show (frameDelta F / 2) * (frameExp F)⁻¹ ≤ ((l3FrameCell N F hfit q hq hnorm).δ / 2) *
    Real.exp (-(frameBetaMax F * (2 * π * frameDen F)))
  rw [frameExp, ← Real.exp_neg]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Frame-small profiles are path-small for the cell. -/
theorem l3FrameCell_small (hε : 0 < ε) (hεF : ε ≤ frameStraightEps F) :
    (l3FrameCell N F hfit q hq hnorm).PathSmall ε := by
  have hδ := l3FrameCell_delta N F hfit q hq hnorm
  have hr0 := l3FrameCell_r0 N F hfit q hq hnorm
  have hrF := l3FrameCell_rF N F hfit q hq hnorm
  have hE : 0 < frameExp F := Real.exp_pos _
  have h0 := frameR0_pos F
  have h1 := frameRF_pos F
  refine ⟨hε, le_trans hεF (le_trans (min_le_left _ _) (by linarith)), ?_⟩
  have h2 : ε * frameExp F ≤ min (frameR0 F) (frameRF F) / 2 := by
    have := le_trans hεF (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  show ε * frameExp F ≤ min (l3FrameCell N F hfit q hq hnorm).r0
    (l3FrameCell N F hfit q hq hnorm).rF / 2
  have h3 : min (frameR0 F) (frameRF F) ≤ min (l3FrameCell N F hfit q hq hnorm).r0
      (l3FrameCell N F hfit q hq hnorm).rF := min_le_min hr0 hrF
  linarith

/-- The frame slow cut keeps the straightened atlas regular. -/
theorem l3FrameCell_cut :
    shiftLip (l3FrameCell N F hfit q hq hnorm) *
      ((l3FrameCell N F hfit q hq hnorm).βmax * frameEps0 F) ≤ 1 / 2 := by
  have hδ := l3FrameCell_delta N F hfit q hq hnorm
  have hδF := frameDelta_pos F
  have hD : (0 : ℝ) < frameDen F := by exact_mod_cast frameDen_pos F
  have hβ := frameBetaMax_pos F
  show 4 * (2 * π * frameDen F) / (l3FrameCell N F hfit q hq hnorm).δ *
    (frameBetaMax F * (frameDelta F / (16 * π * frameDen F * frameBetaMax F))) ≤ 1 / 2
  have e : frameBetaMax F * (frameDelta F / (16 * π * frameDen F * frameBetaMax F)) =
      frameDelta F / (16 * π * frameDen F) := by
    field_simp
  rw [e]
  have h1 : 4 * (2 * π * frameDen F) / (l3FrameCell N F hfit q hq hnorm).δ ≤
      4 * (2 * π * frameDen F) / frameDelta F :=
    div_le_div_of_nonneg_left (by positivity) hδF hδ
  calc 4 * (2 * π * frameDen F) / (l3FrameCell N F hfit q hq hnorm).δ *
        (frameDelta F / (16 * π * frameDen F))
      ≤ 4 * (2 * π * frameDen F) / frameDelta F * (frameDelta F / (16 * π * frameDen F)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 / 2 := by field_simp; ring

end Bounds

#print axioms l3FrameCell
#print axioms l3FrameCell_small
#print axioms l3FrameCell_cut

end Hilbert16.TerminalAnnuli
