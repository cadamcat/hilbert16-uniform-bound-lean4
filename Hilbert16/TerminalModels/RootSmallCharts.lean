import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.AffineStatePieces
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.LaterFrameRootCore
import Hilbert16.TerminalModels.RescaledRootFields
import Hilbert16.TerminalModels.RootShellBoxes
import Hilbert16.TerminalModels.RootShellFit
import Hilbert16.TerminalModels.RootShellLower
import Hilbert16.TerminalModels.RootShellNozero
import Hilbert16.TerminalModels.RootShellSlabs
import Hilbert16.TerminalModels.RootToleranceShrink
import Hilbert16.TerminalModels.TerminalWiden
/-! # Core and rescaled shells of a small-profile simple-root chart

A simple-root box whose profiles are already much smaller than the later
tolerance, and whose root at zero profile is the real slice of a holomorphic
function of the ordinary arguments, is cut by the distance of the state from
that zero-profile root: a thin core, where the state is within the tolerance
of the root, and dyadic shells, where the state measured in units of the
shell size and the profiles divided by that size give a nozero box with a
fixed margin. Bound, room and margin do not depend on the tolerance.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A simple-root box (of any tolerance) with profiles below `θ`, a holomorphic zero-profile
root `R0` of the ordinary arguments on a fixed ball, states within a fixed
window of the zero-profile root, a derivative margin on the doubled window,
and the actual root within `lip * θ` of the zero-profile root. -/
structure SmallRootChart (Q : ScalarIdentityPiece A) (θ : ℝ) where
  tol : ℝ
  box : TerminalBoxForm Q tol
  atlas : Q.HasLiteralChartAtlas
  profile_small : ∀ x ∈ Q.region, ∀ j,
    |box.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1 j| < θ
  root : Space a → Space box.profiles.count → ℝ
  margin : ℝ
  margin_positive : 0 < margin
  bounds : RootBounds box root margin
  profileRoom : ScalarRootProfileRoom Q box.profiles box.factor root margin
  R0 : ComplexSpace box.factor.ordinaryCount → ℂ
  c₀ : ComplexSpace box.factor.ordinaryCount
  r : ℝ
  r_positive : 0 < r
  R0_analytic : AnalyticOnNhd ℂ R0 (ball c₀ (2 * r))
  R0_room : ∀ β ∈ ball c₀ (2 * r), factorArgs β (0 : ComplexSpace box.profiles.count)
    (R0 β) ∈ ball box.factor.center (3 / 2 * box.factor.radius)
  R0_zero : ∀ β ∈ ball c₀ (2 * r),
    box.factor.field.value (factorArgs β (0 : ComplexSpace box.profiles.count) (R0 β)) = 0
  R0_real : ∀ β : Space box.factor.ordinaryCount, complexify β ∈ ball c₀ (2 * r) →
    (R0 (complexify β)).im = 0
  base : ∀ x ∈ Q.region,
    complexify (box.factor.ordinary (fun i => x (Fin.castAdd 2 i))) ∈ ball c₀ r
  center_definable : GloballySubanalyticOn Q.region
    (fun x => shellCenter box.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i)))
  window : ℝ
  window_positive : 0 < window
  window_small : 2 * window * (2 + 2 * r) ≤ box.factor.radius / 8
  state_window : ∀ x ∈ Q.region,
    |(Q.coordinate x).2 - shellCenter box.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))|
      < window
  domain : ∀ x ∈ Q.region,
    ∀ w ∈ ball (shellCenter box.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i)))
      (6 * window),
    complexify (box.factor.arguments (fun i => x (Fin.castAdd 2 i))
      (box.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1) w) ∈
      box.factor.field.domain
  deriv_margin : ∀ x ∈ Q.region,
    ∀ w ∈ ball (shellCenter box.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i)))
      (6 * window),
    margin / 2 ≤ |deriv (box.factor.value (fun i => x (Fin.castAdd 2 i))
      (box.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)) w|
  lip : ℝ
  prox : ∀ x ∈ Q.region,
    |root (fun i => x (Fin.castAdd 2 i))
        (box.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1) -
      shellCenter box.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))| ≤ lip * θ

/-- The frame inequalities a small root chart needs: its own profile and
clock exponents and counts, the rescaled shell bound, the chart radius and
the factor radius as room, and a quarter of the root margin.
Source: 09-subdivision.tex:365–401. -/
structure SmallRootChart.Fits {Q : ScalarIdentityPiece A} {θ : ℝ} (C : SmallRootChart Q θ)
    (F : TerminalAnalyticFrame) : Prop where
  count : C.box.factor.ordinaryCount + C.box.profiles.count + 1 ≤ F.argumentCountBound
  bound : C.box.factor.field.bound ≤ F.analyticBound
  shell_bound : 8 * C.box.factor.field.bound / C.box.factor.radius * (2 + 2 * C.r) ≤
    F.analyticBound
  room : F.room ≤ C.r
  factor_room : F.room ≤ C.box.factor.radius
  margin : F.regularMargin ≤ C.margin / 4
  profile_count : C.box.profiles.count ≤ F.profileCountBound
  profile_powers : ∀ j, (C.box.profiles.clockPower j, C.box.profiles.statePower j) ∈
    F.profilePowers
  clock : C.box.clockPower ∈ F.clockPowers

/-- The whole chart as an affine-chart domain about the zero-profile root. -/
def SmallRootChart.affineDomain {Q : ScalarIdentityPiece A} {θ : ℝ}
    (C : SmallRootChart Q θ) :
    AffineStateDomain Q (shellCenter C.box.factor.ordinary C.R0) where
  region := Q.region
  subset := subset_rfl
  fiber_open := Q.region_fiber_open
  definable := Q.region_definable
  center_definable := C.center_definable

/-- The core of a small root chart: states within `3η/4` of the zero-profile
root. -/
def SmallRootChart.corePiece {Q : ScalarIdentityPiece A} {θ : ℝ}
    (C : SmallRootChart Q θ) (η : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece Q (slabDomain C.affineDomain 0 (3 * η / 4)).region
    (slabDomain C.affineDomain 0 (3 * η / 4)).subset
    (slabDomain C.affineDomain 0 (3 * η / 4)).fiber_open
    (slabDomain C.affineDomain 0 (3 * η / 4)).definable

/-- The core is a simple-root box at the later tolerance in the frame.
Source: 09-subdivision.tex:370–378. -/
theorem SmallRootChart.core_framed {Q : ScalarIdentityPiece A} {θ : ℝ}
    (C : SmallRootChart Q θ) {F : TerminalAnalyticFrame} (hF : C.Fits F)
    {η : ℝ} (hθη : θ ≤ η) (hlip : C.lip * θ ≤ η / 4) :
    FramedPieceForm (C.corePiece η) F η := by
  have hsub : (C.corePiece η).region ⊆ Q.region :=
    (slabDomain C.affineDomain 0 (3 * η / 4)).subset
  have hsmall : ∀ x ∈ (C.corePiece η).region, ∀ j,
      |C.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1 j| < η :=
    fun x hx j => (C.profile_small x (hsub hx) j).trans_le hθη
  have hclose : ∀ x ∈ (C.corePiece η).region,
      |(Q.coordinate x).2 - C.root (fun i => x (Fin.castAdd 2 i))
        (C.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)| < η := by
    intro x hx
    have h1 : |(Q.coordinate x).2 -
        shellCenter C.box.factor.ordinary C.R0 (fun i => x (Fin.castAdd 2 i)) - 0| <
        3 * η / 4 := hx.2
    rw [sub_zero] at h1
    have h2 := C.prox x (hsub hx)
    calc _ ≤ |(Q.coordinate x).2 -
          shellCenter C.box.factor.ordinary C.R0 (fun i => x (Fin.castAdd 2 i))| +
          |shellCenter C.box.factor.ordinary C.R0 (fun i => x (Fin.castAdd 2 i)) -
            C.root (fun i => x (Fin.castAdd 2 i))
              (C.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)| :=
          abs_sub_le _ _ _
      _ < 3 * η / 4 + η / 4 := by
          rw [abs_sub_comm] at h2 ⊢
          rw [abs_sub_comm (shellCenter _ _ _)]
          linarith
      _ = η := by ring
  refine Or.inr (Or.inl ⟨terminalBoxForm_shrink_root hsub rfl rfl C.box hsmall C.root C.margin
    C.margin_positive C.bounds hclose C.profileRoom, ?_, C.atlas.mono_eq hsub rfl⟩)
  exact terminalBoxForm_shrink_root_fits hsub rfl rfl C.box hsmall C.root C.margin
    C.margin_positive C.bounds hclose C.profileRoom ⟨hF.profile_count, hF.profile_powers⟩
    ⟨hF.count, hF.bound, hF.factor_room⟩ hF.clock
    (hF.margin.trans (by linarith [C.margin_positive]))

/-- A shell slab of a small root chart, in the affine chart of scale `σ`. -/
def SmallRootChart.slabPiece {Q : ScalarIdentityPiece A} {θ : ℝ}
    (C : SmallRootChart Q θ) {σ : ℝ} (hσ : 0 < σ) (w0 η : ℝ) : ScalarIdentityPiece A :=
  affineStatePiece Q (shellCenter C.box.factor.ordinary C.R0) hσ
    (slabDomain C.affineDomain (σ * w0) (σ * η))

/-- A shell slab is a nozero box at the later tolerance in the frame.
Source: 09-subdivision.tex:365–401. -/
theorem SmallRootChart.slab_framed {Q : ScalarIdentityPiece A} {θ : ℝ}
    (C : SmallRootChart Q θ) {F : TerminalAnalyticFrame} (hF : C.Fits F)
    {η σ w0 : ℝ} (hη : 0 < η) (hηr : η ≤ C.r) (hσ : 0 < σ) (hσw : σ ≤ C.window)
    (hθ : θ ≤ σ * η) (hlip : C.lip * θ ≤ σ / 4)
    (hring_lo : 1 ≤ |w0| - η) (hring_hi : |w0| + η ≤ 2) :
    FramedPieceForm (C.slabPiece hσ w0 η) F η := by
  have hw0 : |w0| ≤ 2 := by linarith
  have hsmall : σ * (2 + 2 * C.r) ≤ C.box.factor.radius / 8 := by
    have h1 := C.window_small
    have h2 : σ * (2 + 2 * C.r) ≤ C.window * (2 + 2 * C.r) :=
      mul_le_mul_of_nonneg_right hσw (by linarith [C.r_positive])
    nlinarith [C.window_positive, C.r_positive]
  let D := slabDomain C.affineDomain (σ * w0) (σ * η)
  have hsubQ : ∀ x ∈ D.region, x ∈ Q.region := fun x hx => hx.1
  have hball : ∀ x ∈ D.region, ∀ w ∈ ball (shellCenter C.box.factor.ordinary C.R0
      (fun i => x (Fin.castAdd 2 i))) (3 * σ),
      w ∈ ball (shellCenter C.box.factor.ordinary C.R0 (fun i => x (Fin.castAdd 2 i)))
        (6 * C.window) := fun x _ w hw =>
    ball_subset_ball (by linarith [C.window_positive]) hw
  have hlower := shell_slab_lower C.box C.R0 hσ w0 C.affineDomain (η := η)
    C.margin_positive C.root
    (fun x hx => (C.bounds x (hsubQ x hx)).1)
    (fun x hx w hw => C.domain x (hsubQ x hx) w (hball x hx w hw))
    (fun x hx w hw => C.deriv_margin x (hsubQ x hx) w (hball x hx w hw))
    (fun x hx => (C.prox x (hsubQ x hx)).trans hlip) hring_lo hring_hi
  refine Or.inr (Or.inl ⟨shellBox C.box C.R0 C.c₀ C.r_positive C.R0_analytic C.R0_room
    C.R0_zero C.R0_real hσ w0 hw0 hsmall D hηr
    (fun x hx j => (C.profile_small x (hsubQ x hx) j).trans_le hθ)
    (fun x hx => C.base x (hsubQ x hx))
    (fun x hx => slabDomain_chart_mem C.affineDomain hσ w0 x hx)
    (c' := C.margin / 4) (by linarith [C.margin_positive]) hlower, ?_,
    C.atlas.of_state_affine D.subset (shellCenter C.box.factor.ordinary C.R0)
      σ (fun _ _ => rfl)⟩)
  exact shellBox_fitsFrame C.box C.R0 C.c₀ C.r_positive C.R0_analytic C.R0_room
    C.R0_zero C.R0_real hσ w0 hw0 hsmall D hηr
    (fun x hx j => (C.profile_small x (hsubQ x hx) j).trans_le hθ)
    (fun x hx => C.base x (hsubQ x hx))
    (fun x hx => slabDomain_chart_mem C.affineDomain hσ w0 x hx)
    (by linarith [C.margin_positive]) hlower F hF.count hF.shell_bound hF.room hF.margin
    hF.profile_count hF.profile_powers hF.clock

/-- A point of `(0, (n + 1) h)` is within `h` of a grid point `(j + 1) h`. -/
theorem exists_grid_index {h v : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) (hv0 : 0 < v)
    (hv1 : v < (n + 1) * h) : ∃ j : Fin n, |v - ((j : ℝ) + 1) * h| < h := by
  set j0 := ⌊v / h⌋₊ with hj0
  have hvh : 0 ≤ v / h := (div_pos hv0 hh).le
  have hfl := Nat.floor_le hvh
  have hlt := Nat.lt_floor_add_one (v / h)
  rw [← hj0] at hfl hlt
  have hlo : (j0 : ℝ) * h ≤ v := by
    have := mul_le_mul_of_nonneg_right hfl hh.le
    rwa [div_mul_cancel₀ _ hh.ne'] at this
  have hhi : v < ((j0 : ℝ) + 1) * h := by
    have := mul_lt_mul_of_pos_right hlt hh
    rwa [div_mul_cancel₀ _ hh.ne'] at this
  by_cases hz : j0 = 0
  · refine ⟨⟨0, hn⟩, ?_⟩
    rw [hz] at hhi
    simp only [Nat.cast_zero, zero_add, one_mul] at hhi ⊢
    rw [abs_lt]
    constructor <;> linarith
  · have hj0n : j0 ≤ n := by
      by_contra hc
      push Not at hc
      have : ((n : ℝ) + 1) ≤ j0 := by exact_mod_cast hc
      nlinarith
    refine ⟨⟨j0 - 1, by omega⟩, ?_⟩
    have hcast : ((j0 - 1 : ℕ) : ℝ) + 1 = j0 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hz)]
      ring
    rw [hcast, abs_lt]
    constructor <;> nlinarith

/-- With ratio `3/2`, the open shells `(σₖ, 2σₖ)` cover every distance between
`σ₀` and the first shell size beyond a bound. -/
theorem exists_shell_index {s t W : ℝ} (hs : 0 < s) (hst : s < t) (htW : t < W)
    {K : ℕ} (hK : W ≤ (3 / 2 : ℝ) ^ K * s) :
    ∃ k < K, (3 / 2 : ℝ) ^ k * s < t ∧ t < 2 * ((3 / 2 : ℝ) ^ k * s) := by
  classical
  have hex : ∃ n, t ≤ (3 / 2 : ℝ) ^ n * s := ⟨K, by linarith⟩
  have hspec : t ≤ (3 / 2 : ℝ) ^ Nat.find hex * s := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hspec
    linarith
  have hnK : Nat.find hex ≤ K := Nat.find_min' hex (by linarith)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin : ¬ t ≤ (3 / 2 : ℝ) ^ k * s := Nat.find_min hex (by omega)
  push Not at hmin
  refine ⟨k, by omega, hmin, ?_⟩
  have hpos : 0 < (3 / 2 : ℝ) ^ k * s := by positivity
  rw [hk] at hspec
  calc t ≤ (3 / 2 : ℝ) ^ (k + 1) * s := hspec
    _ = 3 / 2 * ((3 / 2 : ℝ) ^ k * s) := by ring
    _ < 2 * ((3 / 2 : ℝ) ^ k * s) := by linarith

/-- A small root chart is cut into a core root box and nozero shell slabs,
all at the later tolerance `η` and in any frame that fits the chart, once the
profiles are below `η² / 32` and the root drift is below `η / 32`.
Internally the slabs have width `η' = 1 / ⌈2 / η⌉`, and the shells grow by
`3 / 2`, so that consecutive shells overlap.
Source: 09-subdivision.tex:365–401. -/
theorem smallRootChart_subdivision {Q : ScalarIdentityPiece A} {θ : ℝ}
    (C : SmallRootChart Q θ) {F : TerminalAnalyticFrame} (hF : C.Fits F)
    {η : ℝ} (hη : 0 < η) (hηr : η ≤ C.r) (hη2 : η ≤ 1 / 2)
    (hθ : θ ≤ η ^ 2 / 32) (hlip : C.lip * θ ≤ η / 32) :
    ∃ D : ScalarPieceSubdivision Q, ∀ k, FramedPieceForm (D.piece k) F η := by
  classical
  -- the slab width
  set m : ℕ := ⌈2 / η⌉₊ with hm
  have h2η : 4 ≤ 2 / η := by rw [le_div_iff₀ hη]; linarith
  have hmge : 2 / η ≤ m := Nat.le_ceil _
  have hmlt : (m : ℝ) < 2 / η + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm4 : (4 : ℝ) ≤ m := h2η.trans hmge
  have hm2 : 2 ≤ m := by exact_mod_cast (show (2 : ℝ) ≤ m by linarith)
  have hmpos : (0 : ℝ) < m := by linarith
  set η' : ℝ := 1 / m with hη'
  have hη'pos : 0 < η' := by positivity
  have hη'le : η' ≤ η / 2 := by
    rw [hη', div_le_iff₀ hmpos]
    have := mul_le_mul_of_nonneg_left hmge (show 0 ≤ η / 2 by positivity)
    rw [show η / 2 * (2 / η) = 1 by field_simp] at this
    linarith
  have hη'ge : η / 4 ≤ η' := by
    rw [hη', le_div_iff₀ hmpos]
    have h1 : (m : ℝ) ≤ 4 / η := by
      have : 2 / η + 1 ≤ 4 / η := by
        rw [show (4 : ℝ) / η = 2 / η + 2 / η by ring]
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ η / 4 by positivity)
    rw [show η / 4 * (4 / η) = 1 by field_simp] at this
    linarith
  have hmη' : (m : ℝ) * η' = 1 := by rw [hη']; field_simp
  -- the shells
  set σ : ℕ → ℝ := fun k => (3 / 2 : ℝ) ^ k * (η' / 2) with hσdef
  have hσpos : ∀ k, 0 < σ k := fun k => by positivity
  have hexK : ∃ K : ℕ, C.window ≤ σ K := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (C.window / (η' / 2))
      (show (1 : ℝ) < 3 / 2 by norm_num)
    refine ⟨K, ?_⟩
    have := (div_lt_iff₀ (show 0 < η' / 2 by positivity)).mp hK
    exact this.le
  set K := Nat.find hexK with hKdef
  have hK : C.window ≤ σ K := Nat.find_spec hexK
  have hσK : ∀ k < K, σ k ≤ C.window := fun k hk => by
    have := Nat.find_min hexK hk
    push Not at this
    exact this.le
  have hσge : ∀ k, η' / 2 ≤ σ k := fun k => by
    have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h := mul_le_mul_of_nonneg_right this (show 0 ≤ η' / 2 by positivity)
    simpa [hσdef] using h
  have hθη' : θ ≤ η' ^ 2 / 2 := by
    have : η ^ 2 / 16 ≤ η' ^ 2 := by nlinarith
    linarith
  have hθσ : ∀ k, θ ≤ σ k * η' := fun k => by
    have := mul_le_mul_of_nonneg_right (hσge k) hη'pos.le
    nlinarith
  have hlipσ : ∀ k, C.lip * θ ≤ σ k / 4 := fun k => by
    have := hσge k
    linarith
  -- the pieces
  let w0 : Bool → ℕ → ℝ := fun b j => (if b then 1 else -1) * (1 + ((j : ℝ) + 1) * η')
  have habs : ∀ b j, |w0 b j| = 1 + ((j : ℝ) + 1) * η' := fun b j => by
    have hp : 0 ≤ 1 + ((j : ℝ) + 1) * η' := by positivity
    cases b
    · show |(if false = true then (1 : ℝ) else -1) * (1 + ((j : ℝ) + 1) * η')| = _
      rw [show ((if false = true then (1 : ℝ) else -1) * (1 + ((j : ℝ) + 1) * η')) =
        -(1 + ((j : ℝ) + 1) * η') by simp, abs_neg, abs_of_nonneg hp]
    · simp [w0, abs_of_nonneg hp]
  let I := Option (Fin K × Bool × Fin (m - 1))
  let pick : I → ScalarIdentityPiece A := fun i =>
    match i with
    | none => C.corePiece η'
    | some ⟨k, b, j⟩ => C.slabPiece (hσpos k) (w0 b j) η'
  have hpick_sub : ∀ i, (pick i).region ⊆ Q.region := fun i => by
    cases i with
    | none => exact fun x hx => hx.1
    | some v => exact fun x hx => hx.1
  have hpick_framed : ∀ i, FramedPieceForm (pick i) F η' := fun i => by
    cases i with
    | none =>
      exact C.core_framed hF (hθη'.trans (by nlinarith)) (by linarith)
    | some v =>
      obtain ⟨k, b, j⟩ := v
      have hj : (j : ℝ) + 2 ≤ m := by
        have : (j : ℕ) + 2 ≤ m := by omega
        exact_mod_cast this
      exact C.slab_framed hF hη'pos (hη'le.trans (by linarith)) (hσpos k) (hσK k k.2)
        (hθσ k) (hlipσ k)
        (by rw [habs]; nlinarith) (by rw [habs]; nlinarith)
  have hcover : ∀ x ∈ Q.region, ∃ i, x ∈ (pick i).region := by
    intro x hx
    set t := (Q.coordinate x).2 -
      shellCenter C.box.factor.ordinary C.R0 (fun i => x (Fin.castAdd 2 i)) with ht
    by_cases hcore : |t| < 3 * η' / 4
    · refine ⟨none, hx, ?_⟩
      rw [sub_zero]
      exact hcore
    · push Not at hcore
      have hwin := C.state_window x hx
      rw [← ht] at hwin
      obtain ⟨k, hk, hlo, hhi⟩ := exists_shell_index (show 0 < η' / 2 by positivity)
        (show η' / 2 < |t| by linarith) hwin (K := K) (by simpa [hσdef] using hK)
      have hσk : 0 < σ k := hσpos k
      have hv0 : 0 < |t| / σ k - 1 := by
        rw [sub_pos, one_lt_div hσk]
        simpa [hσdef] using hlo
      have hv1 : |t| / σ k - 1 < ((m - 1 : ℕ) + 1 : ℝ) * η' := by
        have hcast : (((m - 1 : ℕ) : ℝ) + 1) = m := by
          rw [Nat.cast_sub (by omega)]
          ring
        rw [hcast, hmη', sub_lt_iff_lt_add, div_lt_iff₀ hσk]
        have : |t| < 2 * σ k := by simpa [hσdef] using hhi
        linarith
      obtain ⟨j, hj⟩ := exists_grid_index hη'pos (show 1 ≤ m - 1 by omega) hv0 hv1
      refine ⟨some ⟨⟨k, hk⟩, decide (0 ≤ t), j⟩, hx, ?_⟩
      show |(Q.coordinate x).2 -
          shellCenter C.box.factor.ordinary C.R0 (fun i => x (Fin.castAdd 2 i)) -
          σ k * w0 (decide (0 ≤ t)) j| < σ k * η'
      rw [← ht]
      have key : |t / σ k - w0 (decide (0 ≤ t)) j| < η' := by
        by_cases ht0 : 0 ≤ t
        · have : |t| = t := abs_of_nonneg ht0
          simp only [w0, ht0, decide_true, ite_true, one_mul]
          rw [this] at hj
          calc |t / σ k - (1 + ((j : ℝ) + 1) * η')|
              = |t / σ k - 1 - ((j : ℝ) + 1) * η'| := by ring_nf
            _ < η' := hj
        · push Not at ht0
          have : |t| = -t := abs_of_neg ht0
          simp only [w0, show ¬ (0 ≤ t) from not_le.mpr ht0, decide_false]
          rw [this] at hj
          calc |t / σ k - ((if false = true then 1 else -1) * (1 + ((j : ℝ) + 1) * η'))|
              = |-(-t / σ k - 1 - ((j : ℝ) + 1) * η')| := by simp; ring_nf
            _ = |-t / σ k - 1 - ((j : ℝ) + 1) * η'| := abs_neg _
            _ < η' := hj
      have e : t - σ k * w0 (decide (0 ≤ t)) j = σ k * (t / σ k - w0 (decide (0 ≤ t)) j) := by
        field_simp
      rw [e, abs_mul, abs_of_pos hσk]
      exact mul_lt_mul_of_pos_left key hσk
  let e := Fintype.equivFin I
  refine ⟨{
    count := Fintype.card I
    piece := fun t => pick (e.symm t)
    subset := fun t => hpick_sub (e.symm t)
    dense := ?_ }, fun t => framedPieceForm_widen (hpick_framed (e.symm t))
      (hη'le.trans (by linarith))⟩
  intro p z hz
  obtain ⟨i, hi⟩ := hcover _ hz
  refine mem_iUnion.mpr ⟨e i, subset_closure ?_⟩
  show Fin.append p (planeCoordinates z) ∈ (pick (e.symm (e i))).region
  rw [Equiv.symm_apply_apply]
  exact hi

end Hilbert16.TerminalModels
