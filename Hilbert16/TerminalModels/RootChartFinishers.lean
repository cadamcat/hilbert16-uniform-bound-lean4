import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.TerminalModels.ContactCoverSubdivision
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.LaterFrameRootCore
import Hilbert16.TerminalModels.MixedSignSmall
import Hilbert16.TerminalModels.Pending.RootBoxDefinability
import Hilbert16.TerminalModels.RootChartCover
import Hilbert16.TerminalModels.RootChartPieces
import Hilbert16.TerminalModels.RootHolomorphicCenter
import Hilbert16.TerminalModels.RootShellBoxes
import Hilbert16.TerminalModels.RootSmallCharts
import Hilbert16.TerminalModels.TerminalStateBinPieces
/-! # Small root charts on the all-small cut and on contact charts

On a root chart piece, the all-small cut carries a small root chart whose
zero-profile root is the holomorphic chart at zero profile; a contact chart
carries one whose zero-profile root is the holomorphic chart at the baseline
arguments. Both have bound, room and margin fixed by the prepared box and the
chart radius.
Source: 09-subdivision.tex:115–145,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem append_sub_append {k n : ℕ} (u u' : ComplexSpace k) (v v' : ComplexSpace n) :
    Fin.append u v - Fin.append u' v' = Fin.append (u - u') (v - v') := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right]

theorem norm_le_norm_append {k n : ℕ} (u : ComplexSpace k) (v : ComplexSpace n) :
    ‖u‖ ≤ ‖Fin.append u v‖ ∧ ‖v‖ ≤ ‖Fin.append u v‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    simpa [Fin.append_left] using norm_le_pi_norm (Fin.append u v) (Fin.castAdd n i)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    simpa [Fin.append_right] using norm_le_pi_norm (Fin.append u v) (Fin.natAdd k j)

theorem norm_append_le {k n : ℕ} (u : ComplexSpace k) (v : ComplexSpace n) {M : ℝ}
    (hM : 0 ≤ M) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) : ‖Fin.append u v‖ ≤ M := by
  refine (pi_norm_le_iff_of_nonneg hM).2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simpa [Fin.append_left] using (norm_le_pi_norm u i).trans hu
  · simpa [Fin.append_right] using (norm_le_pi_norm v j).trans hv

theorem complexify_zero (n : ℕ) : complexify (0 : Space n) = 0 := by
  funext i; simp [complexify]

theorem append_zero_analytic {k n : ℕ} (β : ComplexSpace k) :
    AnalyticAt ℂ (fun β : ComplexSpace k => (Fin.append β (0 : ComplexSpace n))) β := by
  have hproj : ∀ j : Fin k, AnalyticAt ℂ (fun v : ComplexSpace k => v j) β :=
    fun j => (ContinuousLinearMap.proj (R := ℂ) j).analyticAt β
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · show AnalyticAt ℂ (fun β : ComplexSpace k =>
      Fin.append β (0 : ComplexSpace n) (Fin.castAdd n i)) β
    simp only [Fin.append_left]
    exact hproj i
  · show AnalyticAt ℂ (fun β : ComplexSpace k =>
      Fin.append β (0 : ComplexSpace n) (Fin.natAdd k j)) β
    simp only [Fin.append_right, Pi.zero_apply]
    exact analyticAt_const

/-- The prepared box restricted to a root chart piece. -/
def RootChartData.box {P : ScalarIdentityPiece A} {ε : ℝ} {R : PreparedRootBox P ε}
    (D : RootChartData R) : TerminalBoxForm D.piece ε :=
  terminalBoxForm_restrict D.subset rfl rfl R.box

/-- The ordinary block of the chart center. -/
def RootChartData.γo {P : ScalarIdentityPiece A} {ε : ℝ} {R : PreparedRootBox P ε}
    (D : RootChartData R) : ComplexSpace R.box.factor.ordinaryCount :=
  fun i => D.γ (Fin.castAdd R.box.profiles.count i)

/-- The profile block of the chart center. -/
def RootChartData.γX {P : ScalarIdentityPiece A} {ε : ℝ} {R : PreparedRootBox P ε}
    (D : RootChartData R) : ComplexSpace R.box.profiles.count :=
  fun j => D.γ (Fin.natAdd R.box.factor.ordinaryCount j)

theorem RootChartData.γ_eq {P : ScalarIdentityPiece A} {ε : ℝ} {R : PreparedRootBox P ε}
    (D : RootChartData R) : D.γ = Fin.append D.γo D.γX :=
  (Fin.append_castAdd_natAdd).symm

/-- Profiles below `θ` give complex profile tuples of norm below `θ`. -/
theorem norm_complexify_lt {n : ℕ} {X : Space n} {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ j, |X j| < θ) : ‖complexify X‖ < θ := by
  refine (pi_norm_lt_iff hθ).2 fun j => ?_
  simpa [complexify, Complex.norm_real, Real.norm_eq_abs] using h j

/-- On the all-small cut of a root chart piece, the actual root and the chart
root at zero profile differ by at most the chart Lipschitz constant times `θ`,
and the zero-profile base stays in the doubled chart ball. -/
theorem rootChart_small_geometry {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    {R : PreparedRootBox P ε} (D : RootChartData R) {θ : ℝ} (hθ : 0 < θ) (hθr : θ ≤ D.r)
    {x : Space (a + 2)} (hx : x ∈ (mixedSignSmallPiece D.box θ).region) :
    Fin.append (complexify (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i))))
        (0 : ComplexSpace R.box.profiles.count) ∈ ball D.γ (2 * D.r) ∧
      ‖complexify (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)‖
        < θ ∧
      |R.root (fun i => x (Fin.castAdd 2 i))
          (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) -
        (D.chart (Fin.append (complexify (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i))))
          (0 : ComplexSpace R.box.profiles.count))).re| ≤ D.lip * θ := by
  have hxD : x ∈ D.region := hx.1
  have hX : ‖complexify (R.box.profiles.value (fun i => x (Fin.castAdd 2 i))
      (P.coordinate x).1 1)‖ < θ :=
    norm_complexify_lt hθ (fun j => mixedSignSmall_profile_lt hε hθ D.box hx j)
  have hg := D.base x hxD
  have hdiff : ‖complexify (Fin.append (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)) -
      Fin.append (complexify (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i))))
        (0 : ComplexSpace R.box.profiles.count)‖ < θ := by
    rw [complexify_append, append_sub_append, sub_self, sub_zero]
    exact lt_of_le_of_lt (norm_append_le _ _ (norm_nonneg _)
      (by rw [norm_zero]; exact norm_nonneg _) le_rfl) hX
  have hg0 : Fin.append (complexify (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i))))
      (0 : ComplexSpace R.box.profiles.count) ∈ ball D.γ (2 * D.r) := by
    rw [mem_ball] at hg ⊢
    calc dist _ D.γ ≤ dist _ (complexify (Fin.append (R.box.factor.ordinary
          (fun i => x (Fin.castAdd 2 i)))
          (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1))) +
          dist (complexify (Fin.append (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
          (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1))) D.γ :=
          dist_triangle _ _ _
      _ < θ + D.r := by
          refine add_lt_add ?_ hg
          rw [dist_comm, dist_eq_norm]; exact hdiff
      _ ≤ 2 * D.r := by linarith
  refine ⟨hg0, hX, ?_⟩
  rw [D.root_eq x hxD]
  have hl := D.lipschitz _ (ball_subset_ball (by linarith [D.r_positive]) hg0) _
    (ball_subset_ball (by linarith [D.r_positive]) hg)
  calc |(D.chart _).re - (D.chart _).re| ≤ ‖D.chart _ - D.chart _‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    _ ≤ D.lip * ‖_ - _‖ := hl
    _ ≤ D.lip * θ := mul_le_mul_of_nonneg_left hdiff.le D.lip_nonneg

/-- The all-small cut of a root chart piece is cut into a core root box and
nozero shell slabs in any frame fitting the prepared box and the chart radius.
Source: 09-subdivision.tex:115–145,365–401. -/
theorem rootChart_small_subdivision {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    {R : PreparedRootBox P ε} (D : RootChartData R) {θ η : ℝ} (hθ : 0 < θ)
    (hθr : θ ≤ D.r) (hwθ : D.lip * θ ≤ D.window)
    (hwin : 2 * (2 * D.window) * (2 + 2 * D.r) ≤ R.box.factor.radius / 8)
    (hs8 : 12 * D.window + D.lip * θ ≤ R.box.factor.radius / 8)
    (hsl : 128 * R.box.factor.field.bound / R.box.factor.radius ^ 2 *
      (12 * D.window + D.lip * θ) ≤ R.margin / 4)
    {F : TerminalAnalyticFrame}
    (hFcount : R.box.factor.ordinaryCount + R.box.profiles.count + 1 ≤ F.argumentCountBound)
    (hFbound : R.box.factor.field.bound ≤ F.analyticBound)
    (hFshell : 8 * R.box.factor.field.bound / R.box.factor.radius * (2 + 2 * D.r) ≤
      F.analyticBound)
    (hFroom : F.room ≤ D.r) (hFroom' : F.room ≤ R.box.factor.radius)
    (hFmargin : F.regularMargin ≤ R.margin / 2 / 4)
    (hFpc : R.box.profiles.count ≤ F.profileCountBound)
    (hFpp : ∀ j, (R.box.profiles.clockPower j, R.box.profiles.statePower j) ∈ F.profilePowers)
    (hFclock : R.box.clockPower ∈ F.clockPowers)
    (hη : 0 < η) (hηr : η ≤ D.r) (hη2 : η ≤ 1 / 2) (hθη : θ ≤ η ^ 2 / 32)
    (hlipη : D.lip * θ ≤ η / 32) :
    ∃ E : ScalarPieceSubdivision (mixedSignSmallPiece D.box θ),
      ∀ k, FramedPieceForm (E.piece k) F η := by
  classical
  let Q := mixedSignSmallPiece D.box θ
  by_cases hne : ∃ x₀, x₀ ∈ Q.region
  swap
  · refine ⟨⟨0, Fin.elim0, fun j => j.elim0, ?_⟩, fun k => k.elim0⟩
    intro p z hz
    exact absurd ⟨_, hz⟩ hne
  obtain ⟨x₀, hx₀⟩ := hne
  have hQP : Q.region ⊆ P.region := fun x hx => D.subset hx.1
  have hRad := R.box.factor.radius_positive
  have hc := R.margin_positive
  have hr := D.r_positive
  -- the profile block of the chart center is small
  have hγX : ‖D.γX‖ < 2 * D.r := by
    have hg := D.base x₀ hx₀.1
    rw [mem_ball, dist_eq_norm, complexify_append, D.γ_eq, append_sub_append] at hg
    have h1 := (norm_le_norm_append _ _).2.trans_lt hg
    have h2 := (rootChart_small_geometry hε D hθ hθr hx₀).2.1
    have h3 := norm_sub_norm_le (complexify (R.box.profiles.value
      (fun i => x₀ (Fin.castAdd 2 i)) (P.coordinate x₀).1 1)) D.γX
    have h4 : ‖D.γX‖ ≤ ‖complexify (R.box.profiles.value (fun i => x₀ (Fin.castAdd 2 i))
        (P.coordinate x₀).1 1) - D.γX‖ + ‖complexify (R.box.profiles.value
        (fun i => x₀ (Fin.castAdd 2 i)) (P.coordinate x₀).1 1)‖ := by
      have := norm_sub_norm_le D.γX (complexify (R.box.profiles.value
        (fun i => x₀ (Fin.castAdd 2 i)) (P.coordinate x₀).1 1))
      rw [norm_sub_rev] at this
      linarith
    linarith
  have hball : ∀ β ∈ ball D.γo (2 * D.r),
      Fin.append β (0 : ComplexSpace R.box.profiles.count) ∈ ball D.γ (4 * D.r) := by
    intro β hβ
    rw [mem_ball, dist_eq_norm] at hβ ⊢
    rw [D.γ_eq, append_sub_append, zero_sub]
    have hle : ‖Fin.append (β - D.γo) (-D.γX)‖ ≤ max ‖β - D.γo‖ ‖D.γX‖ :=
      norm_append_le _ _ ((norm_nonneg _).trans (le_max_left _ _)) (le_max_left _ _)
        (by rw [norm_neg]; exact le_max_right _ _)
    exact hle.trans_lt ((max_lt hβ hγX).trans_le (by linarith))
  have hR0an : AnalyticOnNhd ℂ (fun β => D.chart (Fin.append β
      (0 : ComplexSpace R.box.profiles.count))) (ball D.γo (2 * D.r)) := fun β hβ =>
    AnalyticAt.comp (f := fun β : ComplexSpace R.box.factor.ordinaryCount =>
      Fin.append β (0 : ComplexSpace R.box.profiles.count))
      (D.chart_analytic _ (hball β hβ)) (append_zero_analytic β)
  have hbase : ∀ x ∈ Q.region,
      complexify (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i))) ∈ ball D.γo D.r := by
    intro x hx
    have hg := D.base x hx.1
    rw [mem_ball, dist_eq_norm, complexify_append, D.γ_eq, append_sub_append] at hg
    rw [mem_ball, dist_eq_norm]
    exact (norm_le_norm_append _ _).1.trans_lt hg
  -- realness and identification of the actual root with the chart root
  have hreal_at : ∀ x ∈ Q.region, (D.chart (complexify (Fin.append
      (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
      (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)))) =
      ((R.root (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) : ℝ) : ℂ) := by
    intro x hx
    rw [D.root_eq x hx.1]
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]
    exact D.chart_real _ (ball_subset_ball (by linarith) (D.base x hx.1))
  have hnear : ∀ x ∈ Q.region, ∀ w : ℝ,
      w ∈ ball (shellCenter R.box.factor.ordinary (fun β => D.chart (Fin.append β
        (0 : ComplexSpace R.box.profiles.count))) (fun i => x (Fin.castAdd 2 i)))
        (6 * (2 * D.window)) →
      |w - R.root (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)| ≤
        12 * D.window + D.lip * θ := by
    intro x hx w hw
    rw [mem_ball, Real.dist_eq] at hw
    have hg := (rootChart_small_geometry hε D hθ hθr hx).2.2
    have := abs_sub_le w (shellCenter R.box.factor.ordinary (fun β => D.chart (Fin.append β
        (0 : ComplexSpace R.box.profiles.count))) (fun i => x (Fin.castAdd 2 i)))
      (R.root (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1))
    rw [abs_sub_comm (shellCenter _ _ _)] at this
    have hg' : |R.root (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) -
        shellCenter R.box.factor.ordinary (fun β => D.chart (Fin.append β
        (0 : ComplexSpace R.box.profiles.count))) (fun i => x (Fin.castAdd 2 i))| ≤
        D.lip * θ := hg
    linarith
  have hmarg : ∀ x ∈ Q.region, ∀ w : ℝ,
      |w - R.root (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)| ≤
        12 * D.window + D.lip * θ →
      jointArgs (complexify (Fin.append (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
          (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1))) (w : ℂ) ∈
        ball R.box.factor.center (2 * R.box.factor.radius) ∧
      R.margin / 2 / 2 ≤ |deriv (R.box.factor.value (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)) w| := by
    intro x hx w hw
    have hgb : complexify (Fin.append (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)) ∈
        ball D.γ (4 * D.r) := ball_subset_ball (by linarith) (D.base x hx.1)
    have hroom := D.chart_room _ hgb
    have hm := D.chart_margin _ hgb
    rw [hreal_at x hx] at hroom hm
    have h := chart_root_real_deriv_margin R.box.factor.field R.box.factor.center hRad
      R.box.factor.larger_room _ _ hroom hm hs8 hsl w hw
    refine ⟨h.1, ?_⟩
    have e : R.margin / 2 / 2 = R.margin / 4 := by ring
    rw [e]
    exact h.2
  have hR0real : ∀ β : Space R.box.factor.ordinaryCount, complexify β ∈ ball D.γo (2 * D.r) →
      (D.chart (Fin.append (complexify β) (0 : ComplexSpace R.box.profiles.count))).im = 0 := by
    intro β hβ
    have e : complexify (Fin.append β (0 : Space R.box.profiles.count)) =
        Fin.append (complexify β) (0 : ComplexSpace R.box.profiles.count) := by
      rw [complexify_append, complexify_zero]
    have h := D.chart_real (Fin.append β (0 : Space R.box.profiles.count))
      (by rw [e]; exact hball _ hβ)
    rwa [e] at h
  have hdomain : ∀ x ∈ Q.region, ∀ w ∈ ball (shellCenter R.box.factor.ordinary
      (fun β => D.chart (Fin.append β (0 : ComplexSpace R.box.profiles.count)))
      (fun i => x (Fin.castAdd 2 i))) (6 * (2 * D.window)),
      complexify (R.box.factor.arguments (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) w) ∈
        R.box.factor.field.domain := by
    intro x hx w hw
    have h := (hmarg x hx w (hnear x hx w hw)).1
    rw [show complexify (R.box.factor.arguments (fun i => x (Fin.castAdd 2 i))
      (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) w) =
      jointArgs (complexify (Fin.append (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1))) (w : ℂ)
      from complexify_jointArgs _ _]
    exact R.box.factor.larger_room h
  let C : SmallRootChart Q θ := {
    tol := ε
    box := terminalBoxForm_restrict hQP rfl rfl R.box
    atlas := R.atlas.mono_eq hQP rfl
    profile_small := fun x hx j => mixedSignSmall_profile_lt hε hθ D.box hx j
    root := R.root
    margin := R.margin / 2
    margin_positive := by linarith
    bounds := fun x hx => by
      have h := R.bounds x (hQP hx)
      have hc2 : R.margin / 2 ≤ R.margin := by linarith
      exact ⟨h.1, hc2.trans h.2.1, h.2.2.1, h.2.2.2.1, hc2.trans h.2.2.2.2⟩
    profileRoom := by
      obtain ⟨rad, hrad, h⟩ := R.profileRoom
      exact ⟨rad, hrad, fun x hx Y hY => by
        have h' := h x (hQP hx) Y hY
        exact ⟨h'.1, (show R.margin / 2 ≤ R.margin by linarith).trans h'.2⟩⟩
    R0 := fun β => D.chart (Fin.append β (0 : ComplexSpace R.box.profiles.count))
    c₀ := D.γo
    r := D.r
    r_positive := hr
    R0_analytic := hR0an
    R0_room := fun β hβ => D.chart_room _ (hball β hβ)
    R0_zero := fun β hβ => D.chart_zero _ (hball β hβ)
    R0_real := hR0real
    base := hbase
    center_definable := GloballySubanalyticOn.comp
      (holomorphic_real_definable _ D.γo hr hR0an) Q.region_definable
      (fun x => R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
      (fun j => scalarParameterFunction_definable Q (R.ordinary_definable j)
        (fun _ _ => mem_univ _))
      (fun x hx => hbase x hx)
    window := 2 * D.window
    window_positive := by linarith [D.window_positive]
    window_small := hwin
    state_window := fun x hx => by
      have h1 := D.state_window x hx.1
      have h2 := (rootChart_small_geometry hε D hθ hθr hx).2.2
      have := abs_sub_le (P.coordinate x).2 (R.root (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1))
        (D.chart (Fin.append (complexify (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i))))
          (0 : ComplexSpace R.box.profiles.count))).re
      show |(P.coordinate x).2 - (D.chart (Fin.append (complexify (R.box.factor.ordinary
        (fun i => x (Fin.castAdd 2 i)))) (0 : ComplexSpace R.box.profiles.count))).re| <
        2 * D.window
      linarith
    domain := hdomain
    deriv_margin := fun x hx w hw => (hmarg x hx w (hnear x hx w hw)).2
    lip := D.lip
    prox := fun x hx => (rootChart_small_geometry hε D hθ hθr hx).2.2 }
  exact smallRootChart_subdivision C
    ⟨hFcount, hFbound, hFshell, hFroom, hFroom', hFmargin, hFpc, hFpp, hFclock⟩
    hη hηr hη2 hθη hlipη

end Hilbert16.TerminalModels
