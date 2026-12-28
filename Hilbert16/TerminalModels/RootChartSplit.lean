import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComplexProducts
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.LaterFrameNozero
import Hilbert16.TerminalModels.LaterFrameRootCore
import Hilbert16.TerminalModels.Pending.HolomorphicLipschitz
import Hilbert16.TerminalModels.Pending.LaterFrameSubdivision
import Hilbert16.TerminalModels.Pending.RootBoxDefinability
import Hilbert16.TerminalModels.RootChartCover
import Hilbert16.TerminalModels.RootChartFrames
import Hilbert16.TerminalModels.RootChartPieces
import Hilbert16.TerminalModels.TerminalStateBinPieces
/-! # Splitting a prepared simple-root box before any later tolerance

Before the later tolerance, the prepared box is cut by the size of its factor:
where the factor is not small, it is a nozero box; where it is small, the
state is close to the root, and finitely many holomorphic root charts of the
factor in the ordinary and profile arguments, seeded at realized roots,
identify the actual root there. Every piece has a later frame, so the box has
one.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Where the factor of a prepared root box is not small, the restricted box
is a nozero box, so that part has a later frame.
Source: 09-subdivision.tex:365–401 (order-zero alternative). -/
theorem prepared_root_box_outer_frame {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (R : PreparedRootBox P ε) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
      (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
      (hdef : GloballySubanalytic U),
      (∀ x ∈ P.region, κ < |R.box.factor.value (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)
        (P.coordinate x).2| → x ∈ U) ∧
      HasLaterFrame (restrictScalarPiece P U hU hopen hdef) ε := by
  classical
  have hf := boxFactorValue_definable R.box R.ordinary_definable R.coefficient_definable
  let U : Set (Space (a + 2)) := {x | x ∈ P.region ∧
    (fun _ => κ) x < |R.box.factor.value (fun i => x (Fin.castAdd 2 i))
      (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)
      (P.coordinate x).2|}
  have hU : U ⊆ P.region := fun _ hx => hx.1
  have hdef : GloballySubanalytic U :=
    globallySubanalytic_lt (GloballySubanalyticOn.const P.region_definable κ)
      (globallySubanalyticOn_abs hf)
  have hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U} := by
    intro p
    have hc := (boxFactorValue_fiber_continuousOn R.box p).abs
    have h := hc.isOpen_inter_preimage (P.region_fiber_open p) (isOpen_Ioi (a := κ))
    convert h using 1
    ext z
    simp only [U, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ioi, Fin.append_left]
  refine ⟨U, hU, hopen, hdef, fun x hx hlt => ⟨hx, hlt⟩, ?_⟩
  let Q := restrictScalarPiece P U hU hopen hdef
  exact nozero_box_later_frame hε (terminalBoxForm_restrict (Q := Q) hU rfl rfl R.box)
    (R.atlas.mono_eq hU rfl) hκ (fun x hx => hx.2.le)

/-- One holomorphic root chart of a prepared box, real on real arguments, with
the margin on its ball, gives root chart data on the part of the small-factor
region where the base arguments are in the chart ball and the state is within
the window of the chart root. -/
theorem exists_rootChartData {P : ScalarIdentityPiece A} {ε : ℝ} (R : PreparedRootBox P ε)
    (Rc : ComplexSpace (R.box.factor.ordinaryCount + R.box.profiles.count) → ℂ)
    (γ : ComplexSpace (R.box.factor.ordinaryCount + R.box.profiles.count))
    {r δ₁ : ℝ} (hr : 0 < r) (hrδ : 4 * r ≤ δ₁)
    (hRan : AnalyticOnNhd ℂ Rc (ball γ δ₁))
    (hspec : ∀ β ∈ ball γ δ₁, R.box.factor.field.value (jointArgs β (Rc β)) = 0 ∧
      R.margin / 2 ≤ ‖deriv (fun z => R.box.factor.field.value (jointArgs β z)) (Rc β)‖ ∧
      jointArgs β (Rc β) ∈ ball R.box.factor.center (3 / 2 * R.box.factor.radius) ∧
      (∀ β' : Space (R.box.factor.ordinaryCount + R.box.profiles.count),
        complexify β' = β → (Rc β).im = 0))
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u ∈ ball γ (4 * r), ∀ v ∈ ball γ (4 * r), ‖Rc v - Rc u‖ ≤ L * ‖v - u‖)
    {window κ : ℝ} (hw : 0 < window) (hws : window ≤ R.box.factor.radius / 8)
    (hwl : 128 * R.box.factor.field.bound / R.box.factor.radius ^ 2 * window ≤ R.margin / 4) :
    ∃ D : RootChartData R, D.window = window ∧ D.r = r ∧ D.lip = L ∧
      ∀ x ∈ P.region, |R.box.factor.value (fun i => x (Fin.castAdd 2 i))
          (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)
          (P.coordinate x).2| < 2 * κ →
        complexify (boxBaseArgs R.box x) ∈ ball γ r →
        |(P.coordinate x).2 - (Rc (complexify (boxBaseArgs R.box x))).re| < window →
        x ∈ D.region := by
  classical
  let f : Space (a + 2) → ℝ := fun x => R.box.factor.value (fun i => x (Fin.castAdd 2 i))
    (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) (P.coordinate x).2
  let B0 : Set (Space (a + 2)) := {x | x ∈ P.region ∧ |f x| < (fun _ => 2 * κ) x}
  have hB0 : GloballySubanalytic B0 := globallySubanalytic_lt
    (globallySubanalyticOn_abs (boxFactorValue_definable R.box R.ordinary_definable
      R.coefficient_definable)) (GloballySubanalyticOn.const P.region_definable (2 * κ))
  let B1 : Set (Space (a + 2)) := {x | x ∈ B0 ∧
    (fun j => boxBaseArgs R.box x j) ∈ {y | complexify y ∈ ball γ r}}
  have hB1 : GloballySubanalytic B1 := globallySubanalytic_definable_preimage hB0
    (fun j x => boxBaseArgs R.box x j)
    (fun j => globallySubanalyticOn_mono
      (boxBaseArgs_definable R.box R.ordinary_definable R.coefficient_definable j) hB0
      (fun _ hx => hx.1))
    (globallySubanalytic_complexBall γ hr)
  have hB1sub : B1 ⊆ {x | x ∈ P.region ∧ complexify (boxBaseArgs R.box x) ∈ ball γ r} :=
    fun x hx => ⟨hx.1.1, hx.2⟩
  have hRan2 : AnalyticOnNhd ℂ Rc (ball γ (4 * r)) := fun β hβ =>
    hRan β (ball_subset_ball hrδ hβ)
  let h : Space (a + 2) → ℝ := fun x =>
    |(P.coordinate x).2 - (Rc (complexify (boxBaseArgs R.box x))).re|
  have hh : GloballySubanalyticOn B1 h := by
    have hz : GloballySubanalyticOn B1 (fun x => (P.coordinate x).2) := by
      simpa using globallySubanalyticOn_mono (P.coordinate_definable 1) hB1
        (fun x hx => hx.1.1)
    have hc := globallySubanalyticOn_mono
      (boxChart_definable R.box R.ordinary_definable R.coefficient_definable Rc γ hr
        (fun β hβ => hRan2 β (ball_subset_ball (by linarith) hβ))) hB1
      hB1sub
    exact globallySubanalyticOn_abs (globallySubanalyticOn_sub hz hc)
  let U : Set (Space (a + 2)) := {x | x ∈ B1 ∧ h x < (fun _ => window) x}
  have hU : GloballySubanalytic U :=
    globallySubanalytic_lt hh (GloballySubanalyticOn.const hB1 window)
  have hUsub : U ⊆ P.region := fun x hx => hx.1.1.1
  have hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U} := by
    intro p
    let O0 := {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region}
    let ff : Plane → ℝ := fun z => |R.box.factor.value p
      (R.box.profiles.value p (P.coordinate (Fin.append p (planeCoordinates z))).1 1)
      (P.coordinate (Fin.append p (planeCoordinates z))).2|
    let gg : Plane → ComplexSpace (R.box.factor.ordinaryCount + R.box.profiles.count) :=
      fun z => complexify (boxBaseArgs R.box (Fin.append p (planeCoordinates z)))
    let S1 := O0 ∩ ff ⁻¹' Iio (2 * κ)
    let S2 := S1 ∩ gg ⁻¹' ball γ r
    have hf : ContinuousOn ff O0 := (boxFactorValue_fiber_continuousOn R.box p).abs
    have hO1 : IsOpen S1 := hf.isOpen_inter_preimage (P.region_fiber_open p) isOpen_Iio
    have hgc : ContinuousOn gg O0 :=
      (complexify_continuous _).comp_continuousOn (boxBaseArgs_fiber_continuousOn R.box p)
    have hO2 : IsOpen S2 :=
      (hgc.mono (fun z (hz : z ∈ S1) => hz.1)).isOpen_inter_preimage hO1 isOpen_ball
    have hzc : ContinuousOn (fun z : Plane => (P.coordinate
        (Fin.append p (planeCoordinates z))).2) O0 :=
      fun z hz => (P.coordinate_analytic p z hz).continuousAt.snd.continuousWithinAt
    have hRc : ContinuousOn (fun z : Plane => (Rc (gg z)).re) (O0 ∩ gg ⁻¹' ball γ r) := by
      refine Complex.continuous_re.comp_continuousOn ?_
      refine ContinuousOn.comp (t := ball γ r) ?_ (hgc.mono fun z hz => hz.1) ?_
      · exact (hRan2.continuousOn).mono (ball_subset_ball (by linarith))
      · exact fun z hz => hz.2
    have hhc : ContinuousOn (fun z : Plane => |(P.coordinate
        (Fin.append p (planeCoordinates z))).2 - (Rc (gg z)).re|) S2 :=
      ((hzc.mono (fun z (hz : z ∈ S2) => hz.1.1)).sub
        (hRc.mono (fun z (hz : z ∈ S2) => ⟨hz.1.1, hz.2⟩))).abs
    have hO3 := hhc.isOpen_inter_preimage hO2 (isOpen_Iio (a := window))
    convert hO3 using 1
    ext z
    simp only [U, B1, B0, h, f, S2, S1, ff, gg, O0, mem_setOf_eq, mem_inter_iff,
      mem_preimage, mem_Iio, Fin.append_left]
  have hroot : ∀ x ∈ U, R.root (fun i => x (Fin.castAdd 2 i))
      (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) =
      (Rc (complexify (boxBaseArgs R.box x))).re := by
    intro x hx
    have hβ : complexify (boxBaseArgs R.box x) ∈ ball γ δ₁ :=
      ball_subset_ball (by linarith) hx.1.2
    obtain ⟨hz, hm, hroom, hreal⟩ := hspec _ hβ
    exact prepared_root_eq_chart R x hx.1.1.1 _ (hreal _ rfl) hz hroom hm hws hwl hx.2.le
  refine ⟨{
    region := U
    subset := hUsub
    fiber_open := hopen
    definable := hU
    chart := Rc
    γ := γ
    r := r
    r_positive := hr
    chart_analytic := hRan2
    chart_zero := fun g hg => (hspec g (ball_subset_ball hrδ hg)).1
    chart_room := fun g hg => (hspec g (ball_subset_ball hrδ hg)).2.2.1
    chart_real := fun g hg => (hspec _ (ball_subset_ball hrδ hg)).2.2.2 g rfl
    chart_margin := fun g hg => (hspec g (ball_subset_ball hrδ hg)).2.1
    lip := L
    lip_nonneg := hL
    lipschitz := hlip
    base := fun x hx => hx.1.2
    root_eq := hroot
    window := window
    window_positive := hw
    state_window := fun x hx => by
      rw [hroot x hx]
      exact hx.2 }, rfl, rfl, rfl, fun x hx hf hb hz => ⟨⟨⟨hx, hf⟩, hb⟩, hz⟩⟩

/-- Where the factor of a prepared root box is small, finitely many root
charts with any prescribed window and radius thresholds cover the piece.
Charts are seeded at realized roots (zero, margin and room from the root
bounds and state room), with the uniform radius of the holomorphic root
package; the realized base arguments and roots form a bounded set, so
finitely many charts suffice; the actual root equals the chart root by
uniqueness on the monotone state interval.
Source: 09-subdivision.tex:370–378 (root chart with fixed complex room). -/
theorem prepared_root_box_inner_charts {P : ScalarIdentityPiece A} {ε : ℝ}
    (R : PreparedRootBox P ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {w₀ r₀ : ℝ}, 0 < w₀ → 0 < r₀ →
    ∃ κ : ℝ, 0 < κ ∧ ∃ (n : ℕ) (D : Fin n → RootChartData R),
      (∀ i, (D i).window ≤ w₀ ∧ (D i).r ≤ r₀ ∧ (D i).lip ≤ L) ∧
      ∀ x ∈ P.region, |R.box.factor.value (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)
        (P.coordinate x).2| < 2 * κ → ∃ i, x ∈ (D i).region := by
  classical
  have hRad := R.box.factor.radius_positive
  have hc := R.margin_positive
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, -, -, hchart⟩ := exists_real_root_chart R.box.factor.field
    R.box.factor.center hRad R.box.factor.larger_room hc
  refine ⟨4 * δ₂ / δ₁, by positivity, fun {w₀ r₀} hw₀ hr₀ => ?_⟩
  have hB := R.box.factor.field.bound_positive
  set L := 128 * R.box.factor.field.bound / R.box.factor.radius ^ 2 with hLdef
  have hL : 0 < L := by positivity
  set window := min w₀ (min (R.box.factor.radius / 8) (R.margin / 4 / L)) with hwdef
  have hw : 0 < window := lt_min hw₀ (lt_min (by positivity) (by positivity))
  have hws : window ≤ R.box.factor.radius / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hwl : L * window ≤ R.margin / 4 := by
    have h : window ≤ R.margin / 4 / L := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hL] at h
    linarith
  set κ := R.margin * window / 8 with hκdef
  have hκ : 0 < κ := by positivity
  set r := min (δ₁ / 16) r₀ with hrdef
  have hr : 0 < r := lt_min (by linarith) hr₀
  have hrδ : 4 * r ≤ δ₁ := by
    have := min_le_left (δ₁ / 16) r₀
    linarith
  have hrδ' : 16 * r ≤ δ₁ := by
    have := min_le_left (δ₁ / 16) r₀
    linarith
  let f : Space (a + 2) → ℝ := fun x => R.box.factor.value (fun i => x (Fin.castAdd 2 i))
    (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) (P.coordinate x).2
  let g : Space (a + 2) → ComplexSpace (R.box.factor.ordinaryCount + R.box.profiles.count) :=
    fun x => complexify (boxBaseArgs R.box x)
  let ρ : Space (a + 2) → ℝ := fun x => R.root (fun i => x (Fin.castAdd 2 i))
    (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)
  let Inner : Set (Space (a + 2)) := {x | x ∈ P.region ∧ |f x| < 2 * κ}
  let φ : Space (a + 2) →
      ComplexSpace (R.box.factor.ordinaryCount + R.box.profiles.count) × ℂ :=
    fun x => (g x, (ρ x : ℂ))
  have hseed : ∀ x ∈ P.region,
      jointArgs (g x) (ρ x : ℂ) ∈ ball R.box.factor.center R.box.factor.radius := by
    intro x hx
    have h := (R.stateRoom x hx (ρ x) left_mem_uIcc).1
    have e : complexify (R.box.factor.arguments (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) (ρ x)) =
        jointArgs (g x) (ρ x : ℂ) := complexify_jointArgs _ _
    rw [e] at h
    exact h
  have hzero : ∀ x ∈ P.region,
      R.box.factor.field.value (jointArgs (g x) (ρ x : ℂ)) = 0 := by
    intro x hx
    have hdom := R.box.factor.larger_room
      (ball_subset_ball (by linarith) (hseed x hx))
    have him : complexify (Fin.append (boxBaseArgs R.box x) (fun _ : Fin 1 => ρ x)) ∈
        R.box.factor.field.domain →
        (R.box.factor.field.value (complexify (Fin.append (boxBaseArgs R.box x)
          (fun _ : Fin 1 => ρ x)))).im = 0 :=
      R.box.factor.field.real_values _
    have hre : (R.box.factor.field.value (complexify (Fin.append (boxBaseArgs R.box x)
        (fun _ : Fin 1 => ρ x)))).re = 0 := (R.bounds x hx).1
    rw [complexify_jointArgs] at him hre
    exact Complex.ext hre (him hdom)
  have htb : TotallyBounded (φ '' Inner) := by
    have hbd : Bornology.IsBounded (φ '' Inner) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨‖R.box.factor.center‖ + R.box.factor.radius, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 := hseed x hx.1
      rw [mem_ball, dist_eq_norm] at h1
      have h2 : ‖jointArgs (g x) (ρ x : ℂ)‖ ≤ ‖R.box.factor.center‖ + R.box.factor.radius := by
        have := norm_le_insert' (jointArgs (g x) (ρ x : ℂ)) R.box.factor.center
        linarith
      have h3 := norm_le_norm_jointArgs (g x) (ρ x : ℂ)
      rw [mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (h3.1.trans h2) (h3.2.trans h2)
    exact hbd.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨n, sd, hsdS, hsdcov⟩ := exists_finite_seed_cover Inner φ htb (lt_min hr hδ₂)
  have hcharts : ∀ i, ∃ D : RootChartData R, D.window = window ∧ D.r = r ∧
      D.lip = 4 * δ₂ / δ₁ ∧
      ∀ x ∈ P.region, |f x| < 2 * κ → dist (φ x) (φ (sd i)) < min r δ₂ → x ∈ D.region := by
    intro i
    have hsP : sd i ∈ P.region := (hsdS i).1
    obtain ⟨Rc, hRan, hspec⟩ := hchart (boxBaseArgs R.box (sd i)) (ρ (sd i)) (hseed _ hsP)
      (R.bounds _ hsP).1 (R.bounds _ hsP).2.1
    have hlipc : ∀ u ∈ ball (g (sd i)) (4 * r), ∀ v ∈ ball (g (sd i)) (4 * r),
        ‖Rc v - Rc u‖ ≤ 4 * δ₂ / δ₁ * ‖v - u‖ := by
      intro u hu v hv
      have hF : DifferentiableOn ℂ (fun β => Rc β - (ρ (sd i) : ℂ)) (ball (g (sd i)) δ₁) :=
        hRan.differentiableOn.sub_const _
      have hFb : ∀ β ∈ ball (g (sd i)) δ₁, ‖Rc β - (ρ (sd i) : ℂ)‖ ≤ δ₂ := by
        intro β hβ
        have := (hspec β hβ).1
        rw [mem_ball, dist_eq_norm] at this
        exact this.le
      have hu' : u ∈ ball (g (sd i)) (δ₁ / 2) := ball_subset_ball (by linarith) hu
      have huv : ‖v - u‖ < δ₁ / 2 := by
        rw [mem_ball, dist_eq_norm] at hu hv
        calc ‖v - u‖ = ‖(v - g (sd i)) - (u - g (sd i))‖ := by congr 1; abel
          _ ≤ ‖v - g (sd i)‖ + ‖u - g (sd i)‖ := norm_sub_le _ _
          _ < 4 * r + 4 * r := add_lt_add hv hu
          _ ≤ δ₁ / 2 := by linarith
      have h := norm_sub_le_of_bounded_holomorphic hδ₁ hF hFb hu' huv
      simpa only [sub_sub_sub_cancel_right] using h
    obtain ⟨D, hDw, hDr, hDl, hDmem⟩ := exists_rootChartData R Rc (g (sd i)) hr hrδ hRan
      (fun β hβ => let h := hspec β hβ; ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
      (by positivity) hlipc (κ := κ) hw hws hwl
    refine ⟨D, hDw, hDr, hDl, fun x hx hfx hd => hDmem x hx hfx ?_ ?_⟩
    · have hd1 : dist (g x) (g (sd i)) < r :=
        lt_of_le_of_lt (le_max_left _ _) (hd.trans_le (min_le_left _ _))
      exact hd1
    · have hd1 : dist (g x) (g (sd i)) < min r δ₂ :=
        lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : dist (ρ x : ℂ) (ρ (sd i) : ℂ) < δ₂ :=
        lt_of_le_of_lt (le_max_right _ _) (hd.trans_le (min_le_right _ _))
      have hgβ : g x ∈ ball (g (sd i)) δ₁ :=
        ball_subset_ball (by linarith [min_le_left (δ₁ / 16) r₀]) (hd1.trans_le (min_le_left _ _))
      have hu := (hspec (g x) hgβ).2.2.2.1 (ρ x : ℂ) hd2 (hzero x hx)
      rw [← hu, Complex.ofReal_re]
      have hdist := prepared_root_state_dist R x hx
      have : R.margin / 2 * |(P.coordinate x).2 - ρ x| < R.margin * window / 4 := by
        calc _ ≤ |f x| := hdist
          _ < 2 * κ := hfx
          _ = R.margin * window / 4 := by rw [hκdef]; ring
      have : |(P.coordinate x).2 - ρ x| < window / 2 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      linarith
  choose D hDw hDr hDl hDmem using hcharts
  refine ⟨κ, hκ, n, D, fun i => ⟨(hDw i).le.trans (min_le_left _ _), (hDr i).le.trans
    (min_le_right _ _), (hDl i).le⟩, fun x hx hfx => ?_⟩
  obtain ⟨i, hi⟩ := hsdcov x ⟨hx, hfx⟩
  exact ⟨i, hDmem i x hx hfx hi⟩

/-- A prepared root box is subdivided, before any later tolerance, into an
outer nozero part and root charts whose Lipschitz constant, window and radius
meet the thresholds of `root_chart_later_frame`; every piece has a later frame.
Source: 09-subdivision.tex:365–401. -/
theorem prepared_root_box_split {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (R : PreparedRootBox P ε) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, HasLaterFrame (D.piece k) ε := by
  classical
  obtain ⟨L, -, hinner⟩ := prepared_root_box_inner_charts R
  obtain ⟨w₀, r₀, hw₀, hr₀, hchart⟩ := root_chart_later_frame hε R L
  obtain ⟨κ, hκ, n, C, hCth, hCcov⟩ := hinner hw₀ hr₀
  obtain ⟨U, hU, hopen, hdef, hUcov, hUframe⟩ := prepared_root_box_outer_frame hε R hκ
  let pick : Option (Fin n) → ScalarIdentityPiece A := fun i =>
    match i with
    | none => restrictScalarPiece P U hU hopen hdef
    | some j => (C j).piece
  have hsub : ∀ i, (pick i).region ⊆ P.region := fun i => by
    cases i with
    | none => exact hU
    | some j => exact (C j).subset
  have hframe : ∀ i, HasLaterFrame (pick i) ε := fun i => by
    cases i with
    | none => exact hUframe
    | some j => exact hchart (C j) (hCth j).1 (hCth j).2.1 (hCth j).2.2
  have hcover : ∀ x ∈ P.region, ∃ i, x ∈ (pick i).region := by
    intro x hx
    by_cases hbig : κ < |R.box.factor.value (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)
        (P.coordinate x).2|
    · exact ⟨none, hUcov x hx hbig⟩
    · push Not at hbig
      obtain ⟨j, hj⟩ := hCcov x hx (by linarith)
      exact ⟨some j, hj⟩
  let e := Fintype.equivFin (Option (Fin n))
  refine ⟨{
    count := Fintype.card (Option (Fin n))
    piece := fun t => pick (e.symm t)
    subset := fun t => hsub (e.symm t)
    dense := ?_ }, fun t => hframe (e.symm t)⟩
  intro p z hz
  obtain ⟨i, hi⟩ := hcover _ hz
  refine mem_iUnion.mpr ⟨e i, subset_closure ?_⟩
  show Fin.append p (planeCoordinates z) ∈ (pick (e.symm (e i))).region
  rw [Equiv.symm_apply_apply]
  exact hi

end Hilbert16.TerminalModels
