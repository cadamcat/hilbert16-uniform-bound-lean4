import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.TerminalModels.ContactBoxRoom
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.ContactRootFactor
import Hilbert16.TerminalModels.ContactRootGeometry
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.LaterFrameRootCore
import Hilbert16.TerminalModels.Pending.ContactOrdinaryDefinability
import Hilbert16.TerminalModels.RescaledRootFields
import Hilbert16.TerminalModels.RootChartCover
import Hilbert16.TerminalModels.RootChartFinishers
import Hilbert16.TerminalModels.RootChartPieces
import Hilbert16.TerminalModels.RootHolomorphicCenter
import Hilbert16.TerminalModels.RootShellBoxes
import Hilbert16.TerminalModels.RootSmallCharts
import Hilbert16.TerminalModels.RpowLipschitz
/-! # Small root charts on contact charts of a root chart piece

On a contact chart of a root chart piece, the contact factor is the Euler
power times the original factor at the profiles of the shifted clock. Its
root along the relative clock is the holomorphic chart root at those
profiles, its zero-profile root is the chart root at the baseline profiles,
and the root margin loses at most the factor `2 ^ |λ - 1|`.
Source: 09-subdivision.tex:115–145,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The base arguments at the clock `c p * (1 + s)`. -/
def PreparedRootBox.shiftBase {P : ScalarIdentityPiece A} {ε : ℝ} (R : PreparedRootBox P ε)
    (c : Space a → ℝ) (p : Space a) (s : ℝ) :
    Space (R.box.factor.ordinaryCount + R.box.profiles.count) :=
  Fin.append (R.box.factor.ordinary p) (R.box.profiles.value p (c p * (1 + s)) 1)

/-- The contact margin. -/
def PreparedRootBox.contactMargin {P : ScalarIdentityPiece A} {ε : ℝ}
    (R : PreparedRootBox P ε) : ℝ :=
  (1 / 2 : ℝ) ^ |(R.box.clockPower : ℝ) - 1| * (R.margin / 4)

theorem PreparedRootBox.contactMargin_pos {P : ScalarIdentityPiece A} {ε : ℝ}
    (R : PreparedRootBox P ε) : 0 < R.contactMargin := by
  unfold PreparedRootBox.contactMargin
  have := R.margin_positive
  positivity

/-- The contact root: the chart root at the base arguments of the shifted
clock. -/
def RootChartData.contactRoot {P : ScalarIdentityPiece A} {ε : ℝ} {R : PreparedRootBox P ε}
    (D : RootChartData R) (c : Space a → ℝ) (p : Space a) (Y : Space 1) : ℝ :=
  (D.chart (complexify (R.shiftBase c p (Y 0)))).re

section

variable {P : ScalarIdentityPiece A} {ε : ℝ} {R : PreparedRootBox P ε} (D : RootChartData R)

/-- Value and derivative of the contact factor along the relative clock. -/
theorem contact_value_eq (c : Space a → ℝ)
    (chartCenter : ComplexSpace (R.box.factor.ordinaryCount + R.box.profiles.count + 1))
    {room : ℝ} (hroom : 0 < room)
    (hball : ball (Fin.snoc (α := fun _ => ℂ) chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((R.box.clockPower : ℝ) - 1)
        (boxContactWeight (o := R.box.factor.ordinaryCount) R.box.profiles)
        R.box.factor.field).domain)
    {p : Space a} (hcp : 0 < c p) {s : ℝ} (hs : 0 < 1 + s) :
    (contactChartFactor R.box c chartCenter hroom hball).value p (fun _ : Fin 1 => s) =
      fun w => (1 + s) ^ ((R.box.clockPower : ℝ) - 1) *
        R.box.factor.value p (R.box.profiles.value p (c p * (1 + s)) 1) w := by
  funext w
  exact contactChartFactor_value R.box c chartCenter hroom hball hcp hs w

/-- Where the shifted base is in the chart ball, the contact root is a zero of
the contact factor, and the contact factor keeps the contact margin on the
margin interval about it. -/
theorem contact_root_margin (c : Space a → ℝ)
    (chartCenter : ComplexSpace (R.box.factor.ordinaryCount + R.box.profiles.count + 1))
    {room : ℝ} (hroom : 0 < room)
    (hball : ball (Fin.snoc (α := fun _ => ℂ) chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((R.box.clockPower : ℝ) - 1)
        (boxContactWeight (o := R.box.factor.ordinaryCount) R.box.profiles)
        R.box.factor.field).domain)
    {p : Space a} (hcp : 0 < c p) {s : ℝ} (hsI : s ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (hg : complexify (R.shiftBase c p s) ∈ ball D.γ (4 * D.r))
    {S : ℝ} (hS8 : S ≤ R.box.factor.radius / 8)
    (hSl : 128 * R.box.factor.field.bound / R.box.factor.radius ^ 2 * S ≤ R.margin / 4) :
    (contactChartFactor R.box c chartCenter hroom hball).value p (fun _ : Fin 1 => s)
        (D.contactRoot c p (fun _ => s)) = 0 ∧
      ∀ w : ℝ, |w - D.contactRoot c p (fun _ => s)| ≤ S →
        jointArgs (complexify (R.shiftBase c p s)) (w : ℂ) ∈
          ball R.box.factor.center (2 * R.box.factor.radius) ∧
        R.contactMargin ≤ |deriv ((contactChartFactor R.box c chartCenter hroom hball).value p
          (fun _ : Fin 1 => s)) w| := by
  have hs : 0 < 1 + s := by linarith [hsI.1]
  have hreal := D.chart_real _ hg
  set ρR := D.contactRoot c p (fun _ => s) with hρR
  have hζ : D.chart (complexify (R.shiftBase c p s)) = (ρR : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hreal)
  have hroomR := D.chart_room _ hg
  have hmR := D.chart_margin _ hg
  have hzR := D.chart_zero _ hg
  rw [hζ] at hroomR hmR hzR
  have hmarg := chart_root_real_deriv_margin R.box.factor.field R.box.factor.center
    R.box.factor.radius_positive R.box.factor.larger_room (R.shiftBase c p s) ρR hroomR hmR
    hS8 hSl
  have hval := contact_value_eq c chartCenter hroom hball hcp hs
  have hpow : (1 / 2 : ℝ) ^ |(R.box.clockPower : ℝ) - 1| ≤
      (1 + s) ^ ((R.box.clockPower : ℝ) - 1) := one_add_rpow_ge_half_pow _ hsI
  have hpow0 : 0 ≤ (1 + s) ^ ((R.box.clockPower : ℝ) - 1) := (Real.rpow_pos_of_pos hs _).le
  refine ⟨?_, fun w hw => ⟨(hmarg w hw).1, ?_⟩⟩
  · rw [hval]
    show (1 + s) ^ ((R.box.clockPower : ℝ) - 1) *
      (R.box.factor.field.value (complexify (Fin.append (R.shiftBase c p s)
        (fun _ : Fin 1 => ρR)))).re = 0
    have hzR' : R.box.factor.field.value (jointArgs (complexify (R.shiftBase c p s))
        (ρR : ℂ)) = 0 := hzR
    rw [complexify_jointArgs, hzR', Complex.zero_re, mul_zero]
  · rw [hval, deriv_const_mul_field', abs_mul, abs_of_nonneg hpow0]
    have h2 := (hmarg w hw).2
    have h2' : R.margin / 4 ≤ |deriv (R.box.factor.value p
        (R.box.profiles.value p (c p * (1 + s)) 1)) w| := h2
    unfold PreparedRootBox.contactMargin
    exact mul_le_mul hpow h2' (by linarith [R.margin_positive]) hpow0

/-- Facts at a point of a contact chart of a root chart piece: the bin
geometry, the base arguments at the realized clock, the actual root as the
contact root, and the chart condition. -/
theorem contact_chart_point {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p)
    (hord : ∀ k, GloballySubanalyticOn B (fun p => D.box.factor.ordinary p k))
    (hcoef : ∀ j, GloballySubanalyticOn B (fun p => D.box.profiles.coefficient j p))
    (chartCenter : ComplexSpace (R.box.factor.ordinaryCount + R.box.profiles.count + 1))
    {room : ℝ} (hroom : 0 < room) {ρ : ℝ} (hρ : ρ ≤ 1 / 4) {x : Space (a + 2)}
    (hx : x ∈ (contactChartPiece D.box hc hcpos ρ hord hcoef chartCenter hroom).region) :
    x ∈ P.region ∧ x ∈ D.region ∧ 0 < c (fun i => x (Fin.castAdd 2 i)) ∧
      0 < ((contactClockPiece D.piece hc ρ).coordinate x).1 / c (fun i => x (Fin.castAdd 2 i)) ∧
      ((contactClockPiece D.piece hc ρ).coordinate x).1 / c (fun i => x (Fin.castAdd 2 i)) < ρ ∧
      ((contactClockPiece D.piece hc ρ).coordinate x).2 = (P.coordinate x).2 ∧
      R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 =
        R.box.profiles.value (fun i => x (Fin.castAdd 2 i))
          (c (fun i => x (Fin.castAdd 2 i)) * (1 + ((contactClockPiece D.piece hc ρ).coordinate x).1 /
            c (fun i => x (Fin.castAdd 2 i)))) 1 ∧
      dist (Fin.snoc (jointArgs (complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) 0))
          ((P.coordinate x).2 : ℂ))
          ((((contactClockPiece D.piece hc ρ).coordinate x).1 / c (fun i => x (Fin.castAdd 2 i)) : ℝ) :
            ℂ) : ComplexSpace _) (Fin.snoc (α := fun _ => ℂ) chartCenter (0 : ℂ)) < room := by
  have hbin : x ∈ contactBinRegion D.piece B c ρ := hx.1
  have hxD : x ∈ D.region := hbin.1
  have hcp := hcpos _ hbin.2.1
  have hsmall := contactClockPiece_small_argument D.piece hc hcpos ρ x hbin
  have hcoord := contactClock_coordinate (P := D.piece) hc ρ x
  have hτ : c (fun i => x (Fin.castAdd 2 i)) * (1 + ((contactClockPiece D.piece hc ρ).coordinate x).1 /
      c (fun i => x (Fin.castAdd 2 i))) = (P.coordinate x).1 := by
    rw [hcoord.1]
    field_simp
    show c (fun i => x (Fin.castAdd 2 i)) + ((D.piece.coordinate x).1 - c (fun i => x (Fin.castAdd 2 i))) = (P.coordinate x).1
    ring_nf
    rfl
  refine ⟨D.subset hxD, hxD, hcp, hsmall.1, hsmall.2, hcoord.2, by rw [hτ], ?_⟩
  have himg := contactBinImage_complexify D.box hc hcpos ρ x hbin
  have hch := hx.2
  rw [himg, mem_ball] at hch
  have e : R.shiftBase c (fun i => x (Fin.castAdd 2 i)) 0 =
      Fin.append (D.box.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
        (D.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (c (fun i => x (Fin.castAdd 2 i))) 1) := by
    simp [PreparedRootBox.shiftBase]
    rfl
  rw [e]
  exact hch

theorem norm_jointArgs_zero_le {m : ℕ} (w : ℂ) : ‖jointArgs (0 : ComplexSpace m) w‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [jointArgs, Fin.append_left]
    · simp [jointArgs, Fin.append_right]

theorem dist_jointArgs_le_max {m : ℕ} (β β' : ComplexSpace m) (z z' : ℂ) :
    dist (jointArgs β z) (jointArgs β' z') ≤ max (dist β β') (dist z z') := by
  rw [dist_eq_norm, jointArgs_sub, dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa [jointArgs, Fin.append_left] using (norm_le_pi_norm (β - β') i).trans (le_max_left _ _)
  · simpa [jointArgs, Fin.append_right] using le_max_right ‖β - β'‖ ‖z - z'‖

set_option maxHeartbeats 1600000 in
/-- A contact chart of a root chart piece is cut into a core root box and
nozero shell slabs in any frame fitting the contact factor and the chart
radius. Source: 09-subdivision.tex:115–145,365–401. -/
theorem rootChart_contact_subdivision (hε : 0 < ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p)
    (hord : ∀ k, GloballySubanalyticOn B (fun p => D.box.factor.ordinary p k))
    (hcoef : ∀ j, GloballySubanalyticOn B (fun p => D.box.profiles.coefficient j p))
    (chartCenter : ComplexSpace (R.box.factor.ordinaryCount + R.box.profiles.count + 1))
    {room : ℝ} (hroom : 0 < room)
    (hball : ball (Fin.snoc (α := fun _ => ℂ) chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((R.box.clockPower : ℝ) - 1)
        (boxContactWeight (o := R.box.factor.ordinaryCount) R.box.profiles)
        R.box.factor.field).domain)
    {ρ θ η : ℝ} (hρ : 0 < ρ) (hρθ : ρ ≤ θ) (hρ4 : ρ ≤ 1 / 4) (hρroom : ρ ≤ room)
    (hKρ : profileDrift R.box.profiles ε * ρ ≤ D.r)
    (hLKρ : D.lip * (profileDrift R.box.profiles ε * ρ) ≤ D.window)
    (hroomc : (1 + D.lip) * (6 * D.r) + D.window < 2 * room)
    (hwin : 2 * (2 * D.window) * (2 + 2 * (2 * D.r)) ≤ 2 * room / 8)
    (hw14 : 14 * D.window < 3 * room)
    (hs8 : 13 * D.window ≤ R.box.factor.radius / 8)
    (hsl : 128 * R.box.factor.field.bound / R.box.factor.radius ^ 2 * (13 * D.window) ≤
      R.margin / 4)
    {F : TerminalAnalyticFrame}
    (hFcount : R.box.factor.ordinaryCount + R.box.profiles.count + 1 + 1 ≤ F.argumentCountBound)
    (hFbound : 2 * R.box.factor.field.bound ≤ F.analyticBound)
    (hFshell : 8 * (2 * R.box.factor.field.bound) / (2 * room) * (2 + 2 * (2 * D.r)) ≤
      F.analyticBound)
    (hFroom : F.room ≤ 2 * D.r) (hFroom' : F.room ≤ 2 * room)
    (hFmargin : F.regularMargin ≤ R.contactMargin / 4)
    (hFpc : 1 ≤ F.profileCountBound) (hFpp : ((1 : ℚ), (0 : ℚ)) ∈ F.profilePowers)
    (hFclock : (1 : ℚ) ∈ F.clockPowers)
    (hη : 0 < η) (hηr : η ≤ 2 * D.r) (hη2 : η ≤ 1 / 2) (hθη : θ ≤ η ^ 2 / 32)
    (hlipη : D.lip * profileDrift R.box.profiles ε * θ ≤ η / 32) :
    ∃ E : ScalarPieceSubdivision
        (contactChartPiece D.box hc hcpos ρ hord hcoef chartCenter hroom),
      ∀ k, FramedPieceForm (E.piece k) F η := by
  classical
  let Qc := contactChartPiece D.box hc hcpos ρ hord hcoef chartCenter hroom
  by_cases hne : ∃ x₀, x₀ ∈ Qc.region
  swap
  · refine ⟨⟨0, Fin.elim0, fun j => j.elim0, ?_⟩, fun k => k.elim0⟩
    intro p z hz
    exact absurd ⟨_, hz⟩ hne
  obtain ⟨x₀, hx₀⟩ := hne
  set K := profileDrift R.box.profiles ε with hKdef
  have hK0 : 0 ≤ K := profileDrift_nonneg _ hε.le
  have hr := D.r_positive
  have hw := D.window_positive
  have hL := D.lip_nonneg
  have hRad := R.box.factor.radius_positive
  let f' := contactChartFactor R.box c chartCenter hroom hball
  let Yf : Space (a + 2) → ℝ := fun x =>
    ((contactClockPiece D.piece hc ρ).coordinate x).1 / c (fun i => x (Fin.castAdd 2 i))
  -- the base arguments along the relative clock
  have hdrift : ∀ x ∈ Qc.region, ∀ s ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) s) -
        complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) t)‖ ≤ K * |s - t| := by
    intro x hx s hs t ht
    obtain ⟨-, -, hcp, -⟩ := contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx
    have hbase := fun j => contact_baseline_profile_bound D.box (by linarith) hx.1 hcp j
    have hpd := profile_drift_le R.box.profiles R.box.pure_time (fun i => x (Fin.castAdd 2 i))
      hcp hε.le hbase hs ht
    simp only [PreparedRootBox.shiftBase]
    rw [complexify_append, complexify_append, append_sub_append, sub_self]
    exact norm_append_le _ _ (by positivity) (by rw [norm_zero]; positivity) hpd
  have hYI : ∀ x ∈ Qc.region, Yf x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ 0 < Yf x ∧ Yf x < ρ := by
    intro x hx
    obtain ⟨-, -, -, hY0, hY1, -⟩ := contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx
    exact ⟨⟨by linarith, by linarith⟩, hY0, hY1⟩
  have h0I : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hgY : ∀ x ∈ Qc.region,
      complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) (Yf x)) ∈ ball D.γ D.r := by
    intro x hx
    obtain ⟨-, hxD, -, -, -, -, hX, -⟩ :=
      contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx
    have h := D.base x hxD
    rw [hX] at h
    exact h
  have hroot : ∀ x ∈ Qc.region,
      R.root (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) =
      D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => Yf x) := by
    intro x hx
    obtain ⟨-, hxD, -, -, -, -, hX, -⟩ :=
      contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx
    rw [D.root_eq x hxD]
    unfold RootChartData.contactRoot PreparedRootBox.shiftBase
    rw [← hX]
  have hg0 : ∀ x ∈ Qc.region,
      complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) 0) ∈ ball D.γ (2 * D.r) := by
    intro x hx
    have h1 := hdrift x hx 0 h0I (Yf x) (hYI x hx).1
    have h2 := hgY x hx
    rw [mem_ball, dist_eq_norm] at h2 ⊢
    have h3 : K * |0 - Yf x| ≤ D.r := by
      rw [zero_sub, abs_neg, abs_of_pos (hYI x hx).2.1]
      exact (mul_le_mul_of_nonneg_left (hYI x hx).2.2.le hK0).trans hKρ
    calc ‖complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) 0) - D.γ‖
        ≤ ‖complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) 0) -
            complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) (Yf x))‖ +
          ‖complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) (Yf x)) - D.γ‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < D.r + D.r := add_lt_add_of_le_of_lt (h1.trans h3) h2
      _ = 2 * D.r := by ring
  -- the zero-profile center and the actual root are close
  have hprox : ∀ x ∈ Qc.region,
      |D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => Yf x) -
        D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => 0)| ≤ D.lip * K * Yf x := by
    intro x hx
    have h1 := hdrift x hx (Yf x) (hYI x hx).1 0 h0I
    have hl := D.lipschitz _ (ball_subset_ball (by linarith) (hg0 x hx)) _
      (ball_subset_ball (by linarith) (hgY x hx))
    unfold RootChartData.contactRoot
    calc |(D.chart _).re - (D.chart _).re| ≤ ‖D.chart _ - D.chart _‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      _ ≤ D.lip * ‖_ - _‖ := hl
      _ ≤ D.lip * (K * |Yf x - 0|) := mul_le_mul_of_nonneg_left h1 hL
      _ = D.lip * K * Yf x := by rw [sub_zero, abs_of_pos (hYI x hx).2.1]; ring
  have hcenter : ∀ p : Space a, shellCenter f'.ordinary D.chart p = D.contactRoot c p (fun _ => 0) := by
    intro p
    show (D.chart (complexify (f'.ordinary p))).re = _
    rw [contactChartFactor_ordinary]
    unfold RootChartData.contactRoot PreparedRootBox.shiftBase
    rw [add_zero, mul_one]
  have hmarg : ∀ x ∈ Qc.region, ∀ s ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) s) ∈ ball D.γ (4 * D.r) →
      f'.value (fun i => x (Fin.castAdd 2 i)) (fun _ : Fin 1 => s)
          (D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => s)) = 0 ∧
        ∀ w : ℝ, |w - D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => s)| ≤
            13 * D.window →
          jointArgs (complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) s)) (w : ℂ) ∈
            ball R.box.factor.center (2 * R.box.factor.radius) ∧
          R.contactMargin ≤ |deriv (f'.value (fun i => x (Fin.castAdd 2 i))
            (fun _ : Fin 1 => s)) w| := by
    intro x hx s hs hgs
    obtain ⟨-, -, hcp, -⟩ := contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx
    exact contact_root_margin D c chartCenter hroom hball hcp hs hgs hs8 hsl
  have hgY4 : ∀ x ∈ Qc.region,
      complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) (Yf x)) ∈ ball D.γ (4 * D.r) :=
    fun x hx => ball_subset_ball (by linarith) (hgY x hx)
  have hg04 : ∀ x ∈ Qc.region,
      complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) 0) ∈ ball D.γ (4 * D.r) :=
    fun x hx => ball_subset_ball (by linarith) (hg0 x hx)
  have hrel : ∀ x ∈ Qc.region, (relativeClockProfile c).value (fun i => x (Fin.castAdd 2 i))
      (Qc.coordinate x).1 1 = fun _ => Yf x := fun x _ => relativeClockProfile_value c _ _
  have hbounds : ∀ x ∈ Qc.region,
      f'.value (fun i => x (Fin.castAdd 2 i)) ((relativeClockProfile c).value
          (fun i => x (Fin.castAdd 2 i)) (Qc.coordinate x).1 1)
        (D.contactRoot c (fun i => x (Fin.castAdd 2 i)) ((relativeClockProfile c).value
          (fun i => x (Fin.castAdd 2 i)) (Qc.coordinate x).1 1)) = 0 ∧
      R.contactMargin ≤ |deriv (f'.value (fun i => x (Fin.castAdd 2 i))
          ((relativeClockProfile c).value (fun i => x (Fin.castAdd 2 i)) (Qc.coordinate x).1 1))
        (D.contactRoot c (fun i => x (Fin.castAdd 2 i)) ((relativeClockProfile c).value
          (fun i => x (Fin.castAdd 2 i)) (Qc.coordinate x).1 1))| ∧
      |(Qc.coordinate x).2 - D.contactRoot c (fun i => x (Fin.castAdd 2 i))
          ((relativeClockProfile c).value (fun i => x (Fin.castAdd 2 i)) (Qc.coordinate x).1 1)|
        < D.window + 1 ∧
      f'.value (fun i => x (Fin.castAdd 2 i)) 0 (D.contactRoot c (fun i => x (Fin.castAdd 2 i)) 0)
        = 0 ∧
      R.contactMargin ≤ |deriv (f'.value (fun i => x (Fin.castAdd 2 i)) 0)
        (D.contactRoot c (fun i => x (Fin.castAdd 2 i)) 0)| := by
    intro x hx
    rw [hrel x hx]
    obtain ⟨-, hxD, -, -, -, hz, -, -⟩ :=
      contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx
    have hY := hmarg x hx (Yf x) (hYI x hx).1 (hgY4 x hx)
    have h0 := hmarg x hx 0 h0I (hg04 x hx)
    have hself : ∀ v : ℝ, |v - v| ≤ 13 * D.window := fun v => by
      rw [sub_self, abs_zero]; positivity
    refine ⟨hY.1, (hY.2 _ (hself _)).2, ?_, h0.1, (h0.2 _ (hself _)).2⟩
    have hz' : (Qc.coordinate x).2 = (P.coordinate x).2 := hz
    show |(Qc.coordinate x).2 - D.contactRoot c (fun i => x (Fin.castAdd 2 i))
      (fun _ : Fin 1 => Yf x)| < D.window + 1
    rw [hz', ← hroot x hx]
    linarith [D.state_window x hxD]
  have hprofroom : ∃ radius : ℝ, 0 < radius ∧ ∀ x ∈ Qc.region, ∀ Y : Space 1,
      ‖Y - fun _ => Yf x‖ < radius →
      f'.value (fun i => x (Fin.castAdd 2 i)) Y (D.contactRoot c (fun i => x (Fin.castAdd 2 i)) Y)
        = 0 ∧
      R.contactMargin ≤ |deriv (f'.value (fun i => x (Fin.castAdd 2 i)) Y)
        (D.contactRoot c (fun i => x (Fin.castAdd 2 i)) Y)| := by
    refine ⟨min (1 / 4) (D.r / (K + 1)), lt_min (by norm_num) (by positivity), ?_⟩
    intro x hx Y hY
    have hYf : Y = fun _ => Y 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    have hdist : |Y 0 - Yf x| < min (1 / 4) (D.r / (K + 1)) :=
      lt_of_le_of_lt (by
        have h := norm_le_pi_norm (Y - fun _ => Yf x) 0
        rwa [Pi.sub_apply, Real.norm_eq_abs] at h) hY
    have hsI : Y 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      have h1 := (hYI x hx).2
      have h2 := (abs_lt.mp (hdist.trans_le (min_le_left _ _)))
      exact ⟨by linarith [h2.1], by linarith [h2.2, h1.2]⟩
    have hgs : complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) (Y 0)) ∈
        ball D.γ (4 * D.r) := by
      have h1 := hdrift x hx (Y 0) hsI (Yf x) (hYI x hx).1
      have h2 := hgY x hx
      have h3 : K * |Y 0 - Yf x| ≤ D.r := by
        have hd := hdist.le.trans (min_le_right _ _)
        calc K * |Y 0 - Yf x| ≤ K * (D.r / (K + 1)) := mul_le_mul_of_nonneg_left hd hK0
          _ ≤ D.r := by
              rw [mul_div_assoc']
              rw [div_le_iff₀ (by linarith)]
              nlinarith
      rw [mem_ball, dist_eq_norm] at h2 ⊢
      calc _ ≤ ‖complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) (Y 0)) -
              complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) (Yf x))‖ +
            ‖complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) (Yf x)) - D.γ‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < D.r + D.r := add_lt_add_of_le_of_lt (h1.trans h3) h2
        _ ≤ 4 * D.r := by linarith
    have hm := hmarg x hx (Y 0) hsI hgs
    rw [hYf]
    have hself : |D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => Y 0) -
        D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => Y 0)| ≤ 13 * D.window := by
      rw [sub_self, abs_zero]; positivity
    exact ⟨hm.1, (hm.2 _ hself).2⟩
  obtain ⟨radP, hradP, hpr⟩ := hprofroom
  have hord0 : ∀ p : Space a, f'.ordinary p = R.shiftBase c p 0 := by
    intro p
    rw [contactChartFactor_ordinary]
    unfold PreparedRootBox.shiftBase
    rw [add_zero, mul_one]
  have hargs : ∀ (p : Space a) (Y : Space 1) (w : ℝ),
      complexify (f'.arguments p Y w) =
        factorArgs (complexify (R.shiftBase c p 0)) (complexify Y) (w : ℂ) := by
    intro p Y w
    rw [← hord0]
    exact complexify_factorArgs _ _ _
  have hcdist : ∀ (p : Space a) (Y : Space 1) (w : ℝ),
      dist (complexify (f'.arguments p Y w)) f'.center =
        dist (Fin.snoc (jointArgs (complexify (R.shiftBase c p 0)) (w : ℂ)) ((Y 0 : ℝ) : ℂ) :
          ComplexSpace _) (Fin.snoc (α := fun _ => ℂ) chartCenter (0 : ℂ)) := by
    intro p Y w
    rw [hargs]
    exact contactChartFactor_dist R.box c chartCenter hroom hball _ _ _
  have hchart : ∀ x ∈ Qc.region,
      dist (jointArgs (complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) 0))
        ((P.coordinate x).2 : ℂ)) chartCenter < room := by
    intro x hx
    obtain ⟨-, -, -, -, -, -, -, hch⟩ :=
      contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx
    exact lt_of_le_of_lt (dist_le_dist_snoc _ _ _ _) hch
  let box : TerminalBoxForm Qc (D.window + 1) := {
    profiles := relativeClockProfile c
    pure_time := fun _ => rfl
    factor := f'
    amplitude := fun p => R.box.amplitude p * c p ^ ((R.box.clockPower : ℝ) - 1)
    amplitude_positive := fun x hx => by
      obtain ⟨hxP, -, hcp, -⟩ := contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx
      exact mul_pos (R.box.amplitude_positive x hxP) (Real.rpow_pos_of_pos hcp _)
    clockPower := 1
    profile_small := fun x hx j => by
      rw [hrel x hx]
      have h := hYI x hx
      rw [abs_of_pos h.2.1]
      linarith [h.2.2]
    room := fun x hx => by
      obtain ⟨-, -, -, hY0, hY1, hz, -, -⟩ :=
        contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx
      have key : complexify (f'.arguments (fun j => x (Fin.castAdd 2 j)) (fun _ : Fin 1 => Yf x)
          (P.coordinate x).2) ∈ ball f'.center f'.radius := by
        rw [mem_ball, hcdist]
        refine lt_of_le_of_lt (dist_snoc_le_max _ _ _ _) (max_lt ?_ ?_)
        · exact (hchart x hx).trans (by show room < 2 * room; linarith)
        · rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0]
          show Yf x < 2 * room
          have h1 : Yf x < ρ := hY1
          linarith
      have hz' : (Qc.coordinate x).2 = (P.coordinate x).2 := hz
      rw [hrel x hx, hz']
      exact key
    identity := fun x hx => by
      have hs := contactChartFactor_scalar D.box hc hcpos ρ chartCenter hroom hball x hx.1
      dsimp only
      rw [relativeClockProfile_value, Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one]
      exact hs
    alternative := Or.inr ⟨D.contactRoot c, R.contactMargin, R.contactMargin_pos, hbounds,
      ⟨radP, hradP, fun x hx Y hY => by
        rw [hrel x hx] at hY
        exact hpr x hx Y hY⟩⟩ }
  -- the realized seed point of the chart
  obtain ⟨hx₀P, hx₀D, -, -, -, hz₀, -, -⟩ :=
    contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx₀
  have hroot₀ := hroot x₀ hx₀
  have hgY₀ := hgY x₀ hx₀
  have hreal₀ : D.chart (complexify (R.shiftBase c (fun i => x₀ (Fin.castAdd 2 i)) (Yf x₀))) =
      ((D.contactRoot c (fun i => x₀ (Fin.castAdd 2 i)) (fun _ => Yf x₀) : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact D.chart_real _ (hgY4 x₀ hx₀))
  have hzroot₀ : |(P.coordinate x₀).2 - D.contactRoot c (fun i => x₀ (Fin.castAdd 2 i))
      (fun _ => Yf x₀)| < D.window := by
    rw [← hroot₀]; exact D.state_window x₀ hx₀D
  have hball44 : ∀ β ∈ ball D.γ (2 * (2 * D.r)), β ∈ ball D.γ (4 * D.r) := fun β hβ => by
    rwa [show 2 * (2 * D.r) = 4 * D.r by ring] at hβ
  have hR0room : ∀ β ∈ ball D.γ (2 * (2 * D.r)),
      dist (jointArgs β (D.chart β)) chartCenter < 3 * room := by
    intro β hβ
    have hβ4 := hball44 β hβ
    have h1 : dist β (complexify (R.shiftBase c (fun i => x₀ (Fin.castAdd 2 i)) 0)) < 6 * D.r := by
      have := hg0 x₀ hx₀
      rw [mem_ball] at hβ4 this
      calc _ ≤ dist β D.γ + dist D.γ _ := dist_triangle _ _ _
        _ < 4 * D.r + 2 * D.r := add_lt_add hβ4 (by rw [dist_comm]; exact this)
        _ = 6 * D.r := by ring
    have h2 : dist (D.chart β) ((P.coordinate x₀).2 : ℂ) < D.lip * (5 * D.r) + D.window := by
      have hl := D.lipschitz _ (hgY4 x₀ hx₀) _ hβ4
      have hdβ : ‖β - complexify (R.shiftBase c (fun i => x₀ (Fin.castAdd 2 i)) (Yf x₀))‖ <
          5 * D.r := by
        have := hgY x₀ hx₀
        rw [mem_ball, dist_eq_norm] at hβ4 this
        calc _ ≤ ‖β - D.γ‖ + ‖D.γ - complexify (R.shiftBase c
              (fun i => x₀ (Fin.castAdd 2 i)) (Yf x₀))‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < 4 * D.r + D.r := add_lt_add hβ4 (by rw [norm_sub_rev]; exact this)
          _ = 5 * D.r := by ring
      rw [hreal₀] at hl
      calc dist (D.chart β) ((P.coordinate x₀).2 : ℂ)
          ≤ dist (D.chart β) ((D.contactRoot c (fun i => x₀ (Fin.castAdd 2 i))
              (fun _ => Yf x₀) : ℝ) : ℂ) +
            dist ((D.contactRoot c (fun i => x₀ (Fin.castAdd 2 i)) (fun _ => Yf x₀) : ℝ) : ℂ)
              ((P.coordinate x₀).2 : ℂ) := dist_triangle _ _ _
        _ < D.lip * (5 * D.r) + D.window := by
            refine add_lt_add_of_le_of_lt ?_ ?_
            · rw [dist_eq_norm]
              exact hl.trans (mul_le_mul_of_nonneg_left hdβ.le hL)
            · rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                abs_sub_comm]
              exact hzroot₀
    have h3 := hchart x₀ hx₀
    calc dist (jointArgs β (D.chart β)) chartCenter
        ≤ dist (jointArgs β (D.chart β))
            (jointArgs (complexify (R.shiftBase c (fun i => x₀ (Fin.castAdd 2 i)) 0))
              ((P.coordinate x₀).2 : ℂ)) +
          dist (jointArgs (complexify (R.shiftBase c (fun i => x₀ (Fin.castAdd 2 i)) 0))
              ((P.coordinate x₀).2 : ℂ)) chartCenter := dist_triangle _ _ _
      _ < (1 + D.lip) * (6 * D.r) + D.window + room := by
          refine add_lt_add_of_le_of_lt ?_ h3
          refine (dist_jointArgs_le_max _ _ _ _).trans (max_le ?_ ?_)
          · nlinarith
          · nlinarith
      _ < 3 * room := by linarith
  have hdomE : ∀ β ∈ ball D.γ (2 * (2 * D.r)),
      jointArgs β (D.chart β) ∈ R.box.factor.field.domain := fun β hβ =>
    R.box.factor.larger_room (ball_subset_ball (by linarith) (D.chart_room β (hball44 β hβ)))
  have hR0an : AnalyticOnNhd ℂ D.chart (ball D.γ (2 * (2 * D.r))) := fun β hβ =>
    D.chart_analytic β (hball44 β hβ)
  have hR0room' : ∀ β ∈ ball D.γ (2 * (2 * D.r)),
      factorArgs β (0 : ComplexSpace 1) (D.chart β) ∈ ball f'.center (3 / 2 * f'.radius) := by
    intro β hβ
    have h := contactChartFactor_dist R.box c chartCenter hroom hball β 0 (D.chart β)
    refine Metric.mem_ball.mpr (lt_of_eq_of_lt h ?_)
    refine lt_of_le_of_lt (dist_snoc_le_max _ _ _ _) (max_lt ?_ ?_)
    · have := hR0room β hβ
      show _ < 3 / 2 * (2 * room)
      linarith
    · simp only [Pi.zero_apply, dist_self]
      show (0 : ℝ) < 3 / 2 * (2 * room)
      positivity
  have hR0zero' : ∀ β ∈ ball D.γ (2 * (2 * D.r)),
      f'.field.value (factorArgs β (0 : ComplexSpace 1) (D.chart β)) = 0 := by
    intro β hβ
    rw [contactChartFactor_zero_section R.box c chartCenter hroom hball β _ (hdomE β hβ)]
    exact D.chart_zero β (hball44 β hβ)
  have hR0real' : ∀ β : Space (R.box.factor.ordinaryCount + R.box.profiles.count),
      complexify β ∈ ball D.γ (2 * (2 * D.r)) → (D.chart (complexify β)).im = 0 :=
    fun β hβ => D.chart_real β (hball44 _ hβ)
  have hbase' : ∀ x ∈ Qc.region,
      complexify (f'.ordinary (fun i => x (Fin.castAdd 2 i))) ∈ ball D.γ (2 * D.r) := by
    intro x hx
    rw [hord0]; exact hg0 x hx
  have hcdef : GloballySubanalyticOn Qc.region
      (fun x => shellCenter f'.ordinary D.chart (fun i => x (Fin.castAdd 2 i))) :=
    GloballySubanalyticOn.comp
      (holomorphic_real_definable D.chart D.γ (by linarith : 0 < 2 * D.r) hR0an)
      Qc.region_definable (fun x => f'.ordinary (fun i => x (Fin.castAdd 2 i)))
      (fun k => contactChartFactor_ordinary_definable D.box hc hcpos hord hcoef chartCenter
        hroom hball k)
      (fun x hx => hbase' x hx)
  -- distances from the zero-profile center
  have hcen : ∀ x ∈ Qc.region,
      |(P.coordinate x).2 - shellCenter f'.ordinary D.chart (fun i => x (Fin.castAdd 2 i))| <
        2 * D.window ∧
      |D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => Yf x) -
        shellCenter f'.ordinary D.chart (fun i => x (Fin.castAdd 2 i))| ≤ D.window ∧
      |D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => Yf x) -
        shellCenter f'.ordinary D.chart (fun i => x (Fin.castAdd 2 i))| ≤ D.lip * K * θ := by
    intro x hx
    obtain ⟨-, hxD, -, -, hY1, -, -, -⟩ :=
      contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx
    rw [hcenter]
    have h1 := D.state_window x hxD
    rw [hroot x hx] at h1
    have h2 := hprox x hx
    have hYρ : Yf x < ρ := hY1
    have hLK : 0 ≤ D.lip * K := mul_nonneg hL hK0
    have h3 : D.lip * K * Yf x ≤ D.window := by
      calc D.lip * K * Yf x ≤ D.lip * K * ρ := mul_le_mul_of_nonneg_left hYρ.le hLK
        _ = D.lip * (K * ρ) := by ring
        _ ≤ D.window := hLKρ
    have h4 : D.lip * K * Yf x ≤ D.lip * K * θ :=
      mul_le_mul_of_nonneg_left (hYρ.le.trans hρθ) hLK
    have := abs_sub_le (P.coordinate x).2
      (D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => Yf x))
      (D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => 0))
    refine ⟨by linarith, h2.trans h3, h2.trans h4⟩
  have hsw : ∀ x ∈ Qc.region, |(Qc.coordinate x).2 -
      shellCenter f'.ordinary D.chart (fun i => x (Fin.castAdd 2 i))| < 2 * D.window := by
    intro x hx
    obtain ⟨-, -, -, -, -, hz, -, -⟩ :=
      contact_chart_point D hc hcpos hord hcoef chartCenter hroom hρ4 hx
    have hz' : (Qc.coordinate x).2 = (P.coordinate x).2 := hz
    rw [hz']
    exact (hcen x hx).1
  have hnear : ∀ x ∈ Qc.region, ∀ w ∈ ball (shellCenter f'.ordinary D.chart
      (fun i => x (Fin.castAdd 2 i))) (6 * (2 * D.window)),
      |w - D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => Yf x)| ≤ 13 * D.window ∧
      |w - (P.coordinate x).2| < 14 * D.window := by
    intro x hx w hw
    rw [mem_ball, Real.dist_eq] at hw
    have h := hcen x hx
    constructor
    · have := abs_sub_le w (shellCenter f'.ordinary D.chart (fun i => x (Fin.castAdd 2 i)))
        (D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => Yf x))
      have e := abs_sub_comm (shellCenter f'.ordinary D.chart (fun i => x (Fin.castAdd 2 i)))
        (D.contactRoot c (fun i => x (Fin.castAdd 2 i)) (fun _ => Yf x))
      linarith [h.2.1]
    · have := abs_sub_le w (shellCenter f'.ordinary D.chart (fun i => x (Fin.castAdd 2 i)))
        (P.coordinate x).2
      have e := abs_sub_comm (shellCenter f'.ordinary D.chart (fun i => x (Fin.castAdd 2 i)))
        (P.coordinate x).2
      linarith [h.1]
  have hdom' : ∀ x ∈ Qc.region, ∀ w ∈ ball (shellCenter f'.ordinary D.chart
      (fun i => x (Fin.castAdd 2 i))) (6 * (2 * D.window)),
      complexify (f'.arguments (fun i => x (Fin.castAdd 2 i)) (fun _ : Fin 1 => Yf x) w) ∈
        f'.field.domain := by
    intro x hx w hw
    apply f'.larger_room
    rw [mem_ball, hcdist]
    refine lt_of_le_of_lt (dist_snoc_le_max _ _ _ _) (max_lt ?_ ?_)
    · have h1 := hchart x hx
      have h2 := (hnear x hx w hw).2
      have h3 : dist (jointArgs (complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) 0))
          (w : ℂ)) (jointArgs (complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) 0))
          ((P.coordinate x).2 : ℂ)) ≤ |w - (P.coordinate x).2| := by
        refine (dist_jointArgs_le_max _ _ _ _).trans (max_le ?_ ?_)
        · rw [dist_self]; exact abs_nonneg _
        · rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ dist (jointArgs (complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) 0))
            (w : ℂ)) (jointArgs (complexify (R.shiftBase c (fun i => x (Fin.castAdd 2 i)) 0))
            ((P.coordinate x).2 : ℂ)) + dist (jointArgs (complexify (R.shiftBase c
            (fun i => x (Fin.castAdd 2 i)) 0)) ((P.coordinate x).2 : ℂ)) chartCenter :=
            dist_triangle _ _ _
        _ < 14 * D.window + room := add_lt_add (h3.trans_lt h2) h1
        _ < 2 * f'.radius := by show _ < 2 * (2 * room); linarith
    · have h := (hYI x hx).2
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.1]
      show _ < 2 * (2 * room)
      linarith [h.2]
  have hdm' : ∀ x ∈ Qc.region, ∀ w ∈ ball (shellCenter f'.ordinary D.chart
      (fun i => x (Fin.castAdd 2 i))) (6 * (2 * D.window)),
      R.contactMargin / 2 ≤ |deriv (f'.value (fun i => x (Fin.castAdd 2 i))
        (fun _ : Fin 1 => Yf x)) w| := by
    intro x hx w hw
    have h := ((hmarg x hx (Yf x) (hYI x hx).1 (hgY4 x hx)).2 w (hnear x hx w hw).1).2
    linarith [R.contactMargin_pos]
  have hatlas_dp : D.piece.HasLiteralChartAtlas := R.atlas.mono_eq D.subset rfl
  have hatlas_clock : (contactClockPiece D.piece hc ρ).HasLiteralChartAtlas :=
    hatlas_dp.of_clock_sub (contactClockDomain D.piece hc ρ).subset c
      (fun _ _ => Prod.ext (one_mul _) rfl)
  let C : SmallRootChart Qc θ := {
    tol := D.window + 1
    box := box
    atlas := hatlas_clock.mono_eq
      (fun x hx => by
        rw [contactClockPiece_region_eq hc ρ]
        rw [contactChartPiece_region D.box hc hcpos ρ hord hcoef chartCenter hroom] at hx
        exact hx.1)
      rfl
    profile_small := fun x hx j => by
      rw [hrel x hx]
      have h := hYI x hx
      show |Yf x| < θ
      rw [abs_of_pos h.2.1]
      linarith [h.2.2]
    root := D.contactRoot c
    margin := R.contactMargin
    margin_positive := R.contactMargin_pos
    bounds := hbounds
    profileRoom := ⟨radP, hradP, fun x hx Y hY => by
      rw [hrel x hx] at hY
      exact hpr x hx Y hY⟩
    R0 := D.chart
    c₀ := D.γ
    r := 2 * D.r
    r_positive := by linarith
    R0_analytic := hR0an
    R0_room := hR0room'
    R0_zero := hR0zero'
    R0_real := hR0real'
    base := hbase'
    center_definable := hcdef
    window := 2 * D.window
    window_positive := by linarith
    window_small := hwin
    state_window := hsw
    domain := fun x hx w hw => by
      rw [hrel x hx]
      exact hdom' x hx w hw
    deriv_margin := fun x hx w hw => by
      rw [hrel x hx]
      exact hdm' x hx w hw
    lip := D.lip * K
    prox := fun x hx => by
      rw [hrel x hx]
      exact (hcen x hx).2.2 }
  have hFits : C.Fits F := {
    count := hFcount
    bound := hFbound
    shell_bound := hFshell
    room := hFroom
    factor_room := hFroom'
    margin := hFmargin
    profile_count := hFpc
    profile_powers := fun _ => hFpp
    clock := hFclock }
  exact smallRootChart_subdivision C hFits hη hηr hη2 hθη (by
    show D.lip * K * θ ≤ η / 32
    exact hlipη)

end

end Hilbert16.TerminalModels
