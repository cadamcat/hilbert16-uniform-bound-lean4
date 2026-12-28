import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.TerminalModels.ContactBoxRoom
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactCoverSubdivision
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.ContactRootFinisher
import Hilbert16.TerminalModels.ContactRootGeometry
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.LaterFrameRootCore
import Hilbert16.TerminalModels.RootChartFinishers
import Hilbert16.TerminalModels.RootChartPieces
import Hilbert16.TerminalModels.TerminalWiden
/-! # Later frames of root charts

The frame of a root chart is fixed by the prepared box, the contact rooms and
the chart radius. For every later tolerance, the all-small cut and the
contact charts at a smallness and bin width fixed by the tolerance carry
small root charts, which are cut into framed core and shell pieces.
Source: 09-subdivision.tex:115–145,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A threshold of the form `v / (u + 1)` controls `u * x`. -/
theorem mul_le_of_le_div_succ {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx0 : 0 ≤ x)
    (hx : x ≤ v / (u + 1)) : u * x ≤ v := by
  have h1 : 0 < u + 1 := by linarith
  have h2 : u * x ≤ u * (v / (u + 1)) := mul_le_mul_of_nonneg_left hx hu
  have h3 : u * (v / (u + 1)) ≤ v := by
    rw [← mul_div_assoc, div_le_iff₀ h1]
    nlinarith
  linarith

/-- The frame of a root chart: the exponents and counts of the prepared box
and of contact boxes, the shell bounds for the chart radius and the contact
room, and a quarter of the root and contact margins. -/
def rootChartFrame {P : ScalarIdentityPiece A} {ε : ℝ} (R : PreparedRootBox P ε)
    (r room : ℝ) (hr : 0 < r) (hroom : 0 < room) : TerminalAnalyticFrame where
  clockPowers := {R.box.clockPower, 1}
  statePowers := ∅
  profilePowers := insert ((1 : ℚ), (0 : ℚ))
    (Finset.univ.image fun j => (R.box.profiles.clockPower j, R.box.profiles.statePower j))
  profileCountBound := R.box.profiles.count + 1
  argumentCountBound := R.box.factor.ordinaryCount + R.box.profiles.count + 2
  analyticBound := 2 * R.box.factor.field.bound +
    8 * R.box.factor.field.bound / R.box.factor.radius * (2 + 2 * r) +
    8 * (2 * R.box.factor.field.bound) / (2 * room) * (2 + 2 * (2 * r))
  analyticBound_positive := by
    have := R.box.factor.field.bound_positive
    have := R.box.factor.radius_positive
    positivity
  room := min r (min R.box.factor.radius (2 * room))
  room_positive := lt_min hr (lt_min R.box.factor.radius_positive (by linarith))
  regularMargin := min (R.margin / 2 / 4) (R.contactMargin / 4)
  regularMargin_positive := lt_min (by have := R.margin_positive; positivity)
    (by have := R.contactMargin_pos; positivity)
  rateMargin := 1
  rateMargin_positive := one_pos

set_option maxHeartbeats 1600000 in
/-- Root charts with a Lipschitz constant at most `L`, a narrow enough window
and a small enough chart radius have one frame before every later tolerance.
The window and radius thresholds depend only on the prepared box (its contact
rooms and Cauchy constants) and on `L`. Source: 09-subdivision.tex:115–145 (contact bins and the
baseline charts fixed before the narrowing), 365–401. -/
theorem root_chart_later_frame {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (R : PreparedRootBox P ε) (L : ℝ) :
    ∃ w₀ r₀ : ℝ, 0 < w₀ ∧ 0 < r₀ ∧ ∀ D : RootChartData R, D.window ≤ w₀ → D.r ≤ r₀ →
      D.lip ≤ L → HasLaterFrame D.piece ε := by
  classical
  obtain ⟨width, room, nchart, chartCenter, hwidth, hhalf, hroom, hcenters, hcover⟩ :=
    terminalBox_contact_rooms R.box
  have hB := R.box.factor.field.bound_positive
  have hRad := R.box.factor.radius_positive
  have hc := R.margin_positive
  set smax := min (R.box.factor.radius / 8)
    (R.margin / 4 / (128 * R.box.factor.field.bound / R.box.factor.radius ^ 2)) with hsmax
  have hsmax0 : 0 < smax := lt_min (by positivity) (by positivity)
  have hsmax1 : smax ≤ R.box.factor.radius / 8 := min_le_left _ _
  have hsmax2 : 128 * R.box.factor.field.bound / R.box.factor.radius ^ 2 * smax ≤
      R.margin / 4 := by
    have h := min_le_right (R.box.factor.radius / 8)
      (R.margin / 4 / (128 * R.box.factor.field.bound / R.box.factor.radius ^ 2))
    rw [← hsmax] at h
    have hpos : 0 < 128 * R.box.factor.field.bound / R.box.factor.radius ^ 2 := by positivity
    rw [le_div_iff₀ hpos] at h
    linarith
  set Lp := max L 0 with hLp
  have hLp0 : 0 ≤ Lp := le_max_right _ _
  refine ⟨min (smax / 13) (min (R.box.factor.radius / 128) (room / 96)),
    min 1 (room / (6 * (1 + Lp))), lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    lt_min one_pos (by positivity), ?_⟩
  intro D hDw hDr hDl
  have hw := D.window_positive
  have hr := D.r_positive
  have hL := D.lip_nonneg
  have hDlp : D.lip ≤ Lp := hDl.trans (le_max_left _ _)
  have hw1 : 13 * D.window ≤ smax := by
    have := hDw.trans (min_le_left _ _); linarith
  have hw2 : D.window ≤ R.box.factor.radius / 128 :=
    hDw.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw3 : D.window ≤ room / 96 := hDw.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr1 : D.r ≤ 1 := hDr.trans (min_le_left _ _)
  have hr2 : D.r ≤ room / (6 * (1 + Lp)) := hDr.trans (min_le_right _ _)
  set K := profileDrift R.box.profiles ε with hK
  have hK0 : 0 ≤ K := profileDrift_nonneg _ hε.le
  let F := rootChartFrame R D.r room hr hroom
  refine ⟨F, fun η hη hηε => ?_⟩
  set η₀ := min η (min D.r (1 / 2)) with hη₀
  have hη₀0 : 0 < η₀ := lt_min hη (lt_min hr (by norm_num))
  have hη₀r : η₀ ≤ D.r := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀2 : η₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hη₀η : η₀ ≤ η := min_le_left _ _
  set θ := min (η₀ ^ 2 / 32) (min (η₀ / (32 * (Lp * (K + 1) + 1)))
    (min D.r (D.window / (Lp + 1)))) with hθdef
  have hθ0 : 0 < θ := lt_min (by positivity) (lt_min (by positivity)
    (lt_min hr (by positivity)))
  have hθ1 : θ ≤ η₀ ^ 2 / 32 := min_le_left _ _
  have hθ2 : θ ≤ η₀ / (32 * (Lp * (K + 1) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hθr : θ ≤ D.r :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθw : θ ≤ D.window / (Lp + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hθε : θ ≤ ε := by
    have : η₀ ^ 2 / 32 ≤ η₀ := by nlinarith
    linarith [hη₀η, hηε]
  have hlipθ : D.lip * θ ≤ D.window :=
    (mul_le_mul_of_nonneg_right hDlp hθ0.le).trans
      (mul_le_of_le_div_succ hLp0 hw.le hθ0.le hθw)
  have hden : 0 < 32 * (Lp * (K + 1) + 1) := by positivity
  have hlipη : D.lip * θ ≤ η₀ / 32 := by
    have h1 : θ * (32 * (Lp * (K + 1) + 1)) ≤ η₀ := (le_div_iff₀ hden).mp hθ2
    have h2 : D.lip * θ ≤ Lp * θ := mul_le_mul_of_nonneg_right hDlp hθ0.le
    nlinarith
  have hlipKη : D.lip * K * θ ≤ η₀ / 32 := by
    have h1 : θ * (32 * (Lp * (K + 1) + 1)) ≤ η₀ := (le_div_iff₀ hden).mp hθ2
    have h2 : D.lip * K * θ ≤ Lp * K * θ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDlp hK0) hθ0.le
    nlinarith
  set ρ := min θ (min width (min (1 / 4) (min room (min (D.r / (K + 1))
    (D.window / (Lp * K + 1)))))) with hρdef
  have hρ0 : 0 < ρ := lt_min hθ0 (lt_min hwidth (lt_min (by norm_num) (lt_min hroom
    (lt_min (by positivity) (by positivity)))))
  have hρθ : ρ ≤ θ := min_le_left _ _
  have hρw : ρ ≤ width := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρroom : ρ ≤ room := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hρK : ρ ≤ D.r / (K + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρL : ρ ≤ D.window / (Lp * K + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hKρ : K * ρ ≤ D.r := mul_le_of_le_div_succ hK0 hr.le hρ0.le hρK
  have hLKρ : D.lip * (K * ρ) ≤ D.window := by
    have h := mul_le_of_le_div_succ (mul_nonneg hLp0 hK0) hw.le hρ0.le hρL
    have h2 : D.lip * (K * ρ) ≤ Lp * K * ρ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDlp hK0) hρ0.le
    linarith
  have hroomc : (1 + D.lip) * (6 * D.r) + D.window < 2 * room := by
    have h1 : (1 + D.lip) * (6 * D.r) ≤ (1 + Lp) * (6 * D.r) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (1 + Lp) * (6 * D.r) ≤ room := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (1 + Lp))).mp hr2
      calc (1 + Lp) * (6 * D.r) = D.r * (6 * (1 + Lp)) := by ring
        _ ≤ room := h
    linarith
  have hkB : 0 ≤ 128 * R.box.factor.field.bound / R.box.factor.radius ^ 2 := by positivity
  have hs_win : 2 * (2 * D.window) * (2 + 2 * D.r) ≤ R.box.factor.radius / 8 := by
    calc 2 * (2 * D.window) * (2 + 2 * D.r) ≤ 2 * (2 * D.window) * 4 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ R.box.factor.radius / 8 := by linarith
  have hs_8 : 12 * D.window + D.lip * θ ≤ R.box.factor.radius / 8 := by linarith
  have hs_l : 128 * R.box.factor.field.bound / R.box.factor.radius ^ 2 *
      (12 * D.window + D.lip * θ) ≤ R.margin / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) hkB).trans hsmax2
  have hc_win : 2 * (2 * D.window) * (2 + 2 * (2 * D.r)) ≤ 2 * room / 8 := by
    calc 2 * (2 * D.window) * (2 + 2 * (2 * D.r)) ≤ 2 * (2 * D.window) * 6 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2 * room / 8 := by linarith
  have hc_14 : 14 * D.window < 3 * room := by linarith
  have hc_8 : 13 * D.window ≤ R.box.factor.radius / 8 := by linarith
  have hc_l : 128 * R.box.factor.field.bound / R.box.factor.radius ^ 2 * (13 * D.window) ≤
      R.margin / 4 :=
    (mul_le_mul_of_nonneg_left hw1 hkB).trans hsmax2
  -- frame inequalities
  have hF1 : R.box.factor.field.bound ≤ F.analyticBound := by
    show _ ≤ 2 * R.box.factor.field.bound + _ + _
    have : 0 ≤ 8 * R.box.factor.field.bound / R.box.factor.radius * (2 + 2 * D.r) := by
      positivity
    have : 0 ≤ 8 * (2 * R.box.factor.field.bound) / (2 * room) * (2 + 2 * (2 * D.r)) := by
      positivity
    linarith
  have hF2 : 8 * R.box.factor.field.bound / R.box.factor.radius * (2 + 2 * D.r) ≤
      F.analyticBound := by
    show _ ≤ 2 * R.box.factor.field.bound + _ + _
    have : 0 ≤ 8 * (2 * R.box.factor.field.bound) / (2 * room) * (2 + 2 * (2 * D.r)) := by
      positivity
    linarith
  have hF3 : 2 * R.box.factor.field.bound ≤ F.analyticBound := by
    show _ ≤ 2 * R.box.factor.field.bound + _ + _
    have : 0 ≤ 8 * R.box.factor.field.bound / R.box.factor.radius * (2 + 2 * D.r) := by
      positivity
    have : 0 ≤ 8 * (2 * R.box.factor.field.bound) / (2 * room) * (2 + 2 * (2 * D.r)) := by
      positivity
    linarith
  have hF4 : 8 * (2 * R.box.factor.field.bound) / (2 * room) * (2 + 2 * (2 * D.r)) ≤
      F.analyticBound := by
    show _ ≤ 2 * R.box.factor.field.bound + _ + _
    have : 0 ≤ 8 * R.box.factor.field.bound / R.box.factor.radius * (2 + 2 * D.r) := by
      positivity
    linarith
  have hFroom : F.room ≤ D.r := min_le_left _ _
  have hFroomRad : F.room ≤ R.box.factor.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hFroom2 : F.room ≤ 2 * room := (min_le_right _ _).trans (min_le_right _ _)
  have hFmarg1 : F.regularMargin ≤ R.margin / 2 / 4 := min_le_left _ _
  have hFmarg2 : F.regularMargin ≤ R.contactMargin / 4 := min_le_right _ _
  have hFclockR : R.box.clockPower ∈ F.clockPowers := Finset.mem_insert_self _ _
  have hFclock1 : (1 : ℚ) ∈ F.clockPowers := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hFpp : ∀ j, (R.box.profiles.clockPower j, R.box.profiles.statePower j) ∈
      F.profilePowers := fun j =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hFpp1 : ((1 : ℚ), (0 : ℚ)) ∈ F.profilePowers := Finset.mem_insert_self _ _
  -- the subdivision at η₀
  obtain ⟨E, hE⟩ := exists_contact_cover_subdivision hε hθ0 hθε hρ0 hρw D.box
    R.ordinary_definable R.coefficient_definable chartCenter hroom hcover
    (fun Q => FramedPieceForm Q F η₀)
    (rootChart_small_subdivision hε D hθ0 hθr hlipθ hs_win hs_8 hs_l
      (le_of_eq (by show R.box.factor.ordinaryCount + R.box.profiles.count + 1 =
        R.box.factor.ordinaryCount + R.box.profiles.count + 1 + 1 - 1; omega) |>.trans
        (by show _ ≤ R.box.factor.ordinaryCount + R.box.profiles.count + 2; omega))
      hF1 hF2 hFroom hFroomRad hFmarg1 (by show _ ≤ R.box.profiles.count + 1; omega)
      hFpp hFclockR hη₀0 hη₀r hη₀2 hθ1 hlipη)
    (fun hcB hcposB hordB hcoefB j => rootChart_contact_subdivision D hε hcB hcposB hordB hcoefB
      (chartCenter j) hroom (hcenters j).2 hρ0 hρθ hρ4 hρroom hKρ hLKρ hroomc
      hc_win hc_14 hc_8 hc_l
      (by show _ ≤ R.box.factor.ordinaryCount + R.box.profiles.count + 2; omega)
      hF3 hF4 (hFroom.trans (by linarith)) hFroom2 hFmarg2
      (by show 1 ≤ R.box.profiles.count + 1; omega) hFpp1 hFclock1
      hη₀0 (by linarith) hη₀2 hθ1 hlipKη)
  exact ⟨E, fun k => framedPieceForm_widen (hE k) hη₀η⟩

end Hilbert16.TerminalModels
