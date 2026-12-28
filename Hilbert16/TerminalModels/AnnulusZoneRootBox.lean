import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusFieldFamily
import Hilbert16.TerminalModels.AnnulusGrid
import Hilbert16.TerminalModels.AnnulusMasterField
import Hilbert16.TerminalModels.AnnulusRootZone
import Hilbert16.TerminalModels.AnnulusZoneChart
import Hilbert16.TerminalModels.AnnulusZoneCover
import Hilbert16.TerminalModels.AnnulusZoneField
import Hilbert16.TerminalModels.AnnulusZonePoint
import Hilbert16.TerminalModels.AnnulusZoneSlope
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.LaterFrameRootAssembly
import Hilbert16.TerminalModels.LaterFrameRootCore
import Hilbert16.TerminalModels.Pending.LaterFrameSubdivision
import Hilbert16.TerminalModels.SeedRootBox
/-! # The resonance zone is a union of prepared simple-root boxes

In the resonant weighted chart, cut the zone by finitely many balls of the
parameter-only box arguments and by narrow windows of the rescaled weighted
state. On each cut the box field has a center with uniform room, is small and
has slope at least `1/4`, so the cut is a prepared simple-root box; it has a
later frame, and so has the zone.
Source: 09-subdivision.tex:365–401,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem zC_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (hN : N.Regular)
    (j : Fin N.profiles.count) : GloballySubanalyticOn univ (fun p => zC N p j) := by
  have hU := globallySubanalytic_univ a
  have hpow := globallySubanalyticOn_rpow_rat (zoneU_definable N hN)
    (fun p _ => Real.rpow_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) _)
    (N.profiles.statePower j)
  by_cases h : zExp N j = 0
  · simp only [zC, h, ↓reduceIte]
    exact globallySubanalyticOn_mul (hN.2.1 j) hpow
  · simp only [zC, h, ↓reduceIte]
    exact GloballySubanalyticOn.const hU 0

theorem zCoef_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hN : N.Regular) (j : Fin N.profiles.count) :
    GloballySubanalyticOn univ (fun p => zCoef N j p) := by
  have hU := globallySubanalytic_univ a
  have hpow := globallySubanalyticOn_rpow_rat (zoneU_definable N hN)
    (fun p _ => Real.rpow_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) _)
    (N.profiles.statePower j)
  by_cases h : zExp N j = 0
  · simp only [zCoef, h, ↓reduceIte]
    exact GloballySubanalyticOn.const hU 0
  · simp only [zCoef, h, ↓reduceIte]
    exact globallySubanalyticOn_mul (hN.2.1 j) hpow

theorem zOrd_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hN : N.Regular) (i : Fin (N.factor.ordinaryCount + N.profiles.count)) :
    GloballySubanalyticOn univ (fun p => zOrd N p i) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simpa only [zOrd, Fin.append_left] using hN.1 i
  · simpa only [zOrd, Fin.append_right] using zC_definable N hN j

/-- A compact ball has a finite cover by balls of a given radius. -/
theorem exists_finite_ball_cover (n : ℕ) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (m : ℕ) (c : Fin m → ComplexSpace n), closedBall (0 : ComplexSpace n) M ⊆ ⋃ i, ball (c i) ρ := by
  classical
  obtain ⟨t, -, hcov⟩ := (isCompact_closedBall (0 : ComplexSpace n) M).elim_nhds_subcover
    (fun β => ball β ρ) (fun β _ => ball_mem_nhds β hρ)
  refine ⟨t.card, fun i => (t.equivFin.symm i).1, fun β hβ => ?_⟩
  obtain ⟨γ, hγ, hβγ⟩ := mem_iUnion₂.mp (hcov hβ)
  exact mem_iUnion.mpr ⟨t.equivFin ⟨γ, hγ⟩, by simpa using hβγ⟩

/-- A grid of step `w` starting at `1/2` meets every point of `[1/2, 3/2]`
within `w`. -/
theorem exists_zone_grid_index {w : ℝ} (hw : 0 < w) {v : ℝ} (hv1 : 1 / 2 ≤ v) (hv2 : v ≤ 3 / 2) :
    ∃ b : Fin (⌈1 / w⌉₊ + 1), |v - (1 / 2 + (b : ℕ) * w)| < w := by
  set t := (v - 1 / 2) / w with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hw.le
  have hfl := Nat.floor_le ht0
  have hlt := Nat.lt_floor_add_one t
  have hb : ⌊t⌋₊ < ⌈1 / w⌉₊ + 1 := by
    have h1 : t ≤ 1 / w := by rw [ht]; gcongr; linarith
    have h2 : (⌊t⌋₊ : ℝ) ≤ ⌈1 / w⌉₊ := hfl.trans (h1.trans (Nat.le_ceil _))
    exact Nat.lt_succ_of_le (by exact_mod_cast h2)
  refine ⟨⟨⌊t⌋₊, hb⟩, ?_⟩
  simp only
  have e1 : (⌊t⌋₊ : ℝ) * w ≤ v - 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hfl hw.le
    rwa [ht, div_mul_cancel₀ _ hw.ne'] at this
  have e2 : v - 1 / 2 < (⌊t⌋₊ : ℝ) * w + w := by
    have := mul_lt_mul_of_pos_right hlt hw
    rw [ht, div_mul_cancel₀ _ hw.ne', add_mul, one_mul] at this
    exact this
  rw [abs_lt]; constructor <;> linarith

/-- Box arguments near a product center. -/
theorem complexify_append3_mem_ball {n r : ℕ} (u : Space n) (Y : Space r) (v : ℝ)
    (cu : ComplexSpace n) (vb : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hu : complexify u ∈ ball cu ρ)
    (hY : ‖Y‖ < ρ) (hv : |v - vb| < ρ) :
    complexify (Fin.append (Fin.append u Y) (fun _ : Fin 1 => v)) ∈
      ball (Fin.append (Fin.append cu (0 : ComplexSpace r)) (fun _ : Fin 1 => (vb : ℂ))) ρ := by
  rw [mem_ball, dist_pi_lt_iff hρ]
  rw [mem_ball, dist_pi_lt_iff hρ] at hu
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa [complexify, Fin.append_left] using hu i
    · simp only [complexify, Fin.append_left, Fin.append_right, Pi.zero_apply, dist_zero_right,
        Complex.norm_real]
      exact (norm_le_pi_norm Y j).trans_lt hY
  · simp only [complexify, Fin.append_right, Complex.dist_eq, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact hv

/-- Near the state-rate resonance, where the generators not parallel to the
resonant weight are small, the annulus is a finite union of prepared
simple-root boxes in the chart of the rescaled weighted state, so it has a
later frame. Source: 09-subdivision.tex:365–401,556–650. -/
theorem annulus_zone_root_box {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas)
    (hm : N.statePower ≠ 1) (hl : N.clockPower ≠ 0) :
    ∃ κ δ₀ : ℝ, 0 < κ ∧ 0 < δ₀ ∧
      ∀ Q : ScalarIdentityPiece A, Q.region ⊆ P.region → Q.coordinate = P.coordinate →
        Q.scalar = P.scalar →
        (∀ x ∈ Q.region, |annulusStateRate N x - annulusResonantRate N| < κ ∧
          ∀ k, N.profiles.clockPower k - annulusResonantWeight N * N.profiles.statePower k ≠ 0 →
            |annulusGen N x k| < δ₀) →
        HasLaterFrame Q ε := by
  classical
  have hR : annulusResonantRate N ≠ 0 := by
    have hm1 : (N.statePower : ℝ) - 1 ≠ 0 := by
      intro h; apply hm; exact_mod_cast (sub_eq_zero.mp h)
    unfold annulusResonantRate
    exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hl)) hm1
  set Rr := annulusResonantRate N with hRr
  have hRpos : 0 < |Rr| := abs_pos.mpr hR
  set mabs := |(N.statePower : ℝ)|
  -- the room of the compact set of box arguments
  obtain ⟨δK, hδK, hthick⟩ := (zK_compact N).exists_cthickening_subset_open
    (zField N).domain_open (zK_subset_domain N)
  set ρb := δK / 32 with hρbdef
  have hρb : 0 < ρb := by positivity
  obtain ⟨w₀, s₀, hw₀, hs₀, hseed⟩ := exists_seed_root_box (A := A) (zProfiles N)
    (n := N.factor.ordinaryCount + N.profiles.count) (zField N) hρb
  set t := min (1 / 16) (min (1 / (4 * (mabs + 1))) (s₀ / 2)) with htdef
  have ht : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set κ := |Rr| * t with hκdef
  set w := min w₀ ρb with hwdef
  have hw : 0 < w := lt_min hw₀ hρb
  set S := zS2 N + 1 with hSdef
  have hS : 0 < S := by have := zS2_nonneg N; linarith
  set δ₀ := w / (2 * S) with hδ₀def
  have hδ₀ : 0 < δ₀ := by positivity
  have hκ1 : κ ≤ |Rr| / 16 := by
    have : t ≤ 1 / 16 := min_le_left _ _
    rw [hκdef]; nlinarith
  have hκ2 : mabs * κ ≤ |Rr| / 4 := by
    have h1 : t ≤ 1 / (4 * (mabs + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : mabs * t ≤ 1 / 4 := by
      have hm0 : 0 ≤ mabs := abs_nonneg _
      calc mabs * t ≤ mabs * (1 / (4 * (mabs + 1))) := mul_le_mul_of_nonneg_left h1 hm0
        _ ≤ 1 / 4 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    calc mabs * κ = |Rr| * (mabs * t) := by rw [hκdef]; ring
      _ ≤ |Rr| * (1 / 4) := mul_le_mul_of_nonneg_left h2 hRpos.le
      _ = |Rr| / 4 := by ring
  have hκs : 2 * κ / |Rr| ≤ s₀ := by
    have : t ≤ s₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    rw [hκdef, mul_comm |Rr| t, ← mul_assoc, mul_div_assoc, div_self hRpos.ne', mul_one]
    linarith
  refine ⟨κ, δ₀, by positivity, hδ₀, fun Q hQP hQc hQs hQ => ?_⟩
  -- the parameter-only centers and the state windows
  obtain ⟨nC, oc, hcov⟩ := exists_finite_ball_cover (N.factor.ordinaryCount + N.profiles.count)
    (zM N) hρb
  set nB := ⌈1 / w⌉₊ + 1
  let vb : Fin nB → ℝ := fun b => 1 / 2 + (b : ℕ) * w
  let Zp := zonePiece N hN hR
  let Zq := restrictScalarPiece Zp Q.region hQP Q.region_fiber_open Q.region_definable
  let U : Fin nC → Fin nB → Set (Space (a + 2)) := fun i b =>
    cutRegion (centerRegion Zq (zOrd N) (oc i) ρb) (fun x => (Zq.coordinate x).2)
      (fun _ => vb b - w) (fun _ => vb b + w)
  have hUQ : ∀ i b, U i b ⊆ Q.region := fun i b x hx => hx.1.1
  have hUdef : ∀ i b, GloballySubanalytic (U i b) := fun i b =>
    cutRegion_definable (centerRegion_definable Zq (zOrd N) (zOrd_definable N hN) (oc i) ρb)
      (globallySubanalyticOn_mono (coordinate_snd_definable Zq)
        (centerRegion_definable Zq (zOrd N) (zOrd_definable N hN) (oc i) ρb) (fun x hx => hx.1))
      (GloballySubanalyticOn.const (globallySubanalytic_univ a) _)
      (GloballySubanalyticOn.const (globallySubanalytic_univ a) _)
  have hUopen : ∀ i b p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U i b} :=
    fun i b p => cutRegion_fiber_open (centerRegion_fiber_open Zq (zOrd N) (oc i) ρb)
      (fun p => (coordinate_snd_continuousOn Zq p).mono (fun z hz => hz.1)) _ _ p
  let W : Fin nC → Fin nB → ScalarIdentityPiece A := fun i b =>
    restrictScalarPiece Zq (U i b) (hUQ i b) (hUopen i b) (hUdef i b)
  -- the analysis at a point of the zone
  have hpt : ∀ x ∈ Q.region,
      Zp.coordinate x = ((P.coordinate x).1, zoneV N x) ∧
      (0 < N.amplitude (fun i => x (Fin.castAdd 2 i)) * Rr ∧
      |zoneV N x - 1| ≤ 5 / 12 ∧
      Zp.scalar (fun i => x (Fin.castAdd 2 i)) (Zp.coordinate x) =
        |((annulusResonantWeight N : ℚ) : ℝ)| *
          (zField N).realValue (seedArgs (zOrd N) (fun i => x (Fin.castAdd 2 i))
            (zY N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1) (zoneV N x)) ∧
      |(zField N).realValue (seedArgs (zOrd N) (fun i => x (Fin.castAdd 2 i))
            (zY N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1) (zoneV N x))| ≤
        2 * κ / |Rr| ∧
      1 / 4 ≤ |deriv (fun v => (zField N).realValue (seedArgs (zOrd N)
            (fun i => x (Fin.castAdd 2 i)) (zY N (fun i => x (Fin.castAdd 2 i))
            (P.coordinate x).1) v)) (zoneV N x)|) ∧
      ‖zY N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1‖ < w ∧
      complexify (seedArgs (zOrd N) (fun i => x (Fin.castAdd 2 i))
        (zY N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1) (zoneV N x)) ∈ zK N := by
    intro x hxQ
    have hxP := hQP hxQ
    obtain ⟨hrate, hgen⟩ := hQ x hxQ
    have zp := zone_point hε4 N hN hm hR hκ1 hκ2 hxP hrate
    refine ⟨zonePiece_coordinate N hN hR hxP, zp, ?_, zone_args_mem_zK hε4 N hR hxP zp.2.1⟩
    rw [pi_norm_lt_iff hw]
    intro j
    obtain ⟨hb, hpar⟩ := zone_cY_bound N hR hxP zp.2.1 j
    have hYj : |zY N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 j| ≤
        |annulusGen N x j| * (2 : ℝ) ^ |zEs N j| := by
      have := abs_nonneg (zC N (fun i => x (Fin.castAdd 2 i)) j)
      exact le_trans (by unfold zY; linarith) hb
    rw [Real.norm_eq_abs]
    by_cases hj : zExp N j = 0
    · have h0 : zY N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 j = 0 := hpar hj
      rw [h0, abs_zero]; exact hw
    · have hXj : |annulusGen N x j| < δ₀ := hgen j hj
      have h2 : (2 : ℝ) ^ |zEs N j| ≤ S := by have := two_pow_le_zS2 N j; linarith
      have h3 : (0 : ℝ) < 2 ^ |zEs N j| := by positivity
      calc |zY N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 j|
          ≤ |annulusGen N x j| * 2 ^ |zEs N j| := hYj
        _ ≤ δ₀ * S := mul_le_mul hXj.le h2 h3.le hδ₀.le
        _ = w / 2 := by rw [hδ₀def]; field_simp
        _ < w := by linarith
  -- the subdivision of the zone
  let I := Fin nC × Fin nB
  let e := Fintype.equivFin I
  let D : ScalarPieceSubdivision Q :=
    { count := Fintype.card I
      piece := fun k => W (e.symm k).1 (e.symm k).2
      subset := fun k => hUQ _ _
      dense := by
        intro p z hz
        set x := Fin.append p (planeCoordinates z) with hxdef
        have hxQ : x ∈ Q.region := hz
        obtain ⟨hcoord, zp, -, hK⟩ := hpt x hxQ
        have hpx : (fun i => x (Fin.castAdd 2 i)) = p := by
          funext i; simp [hxdef, Fin.append_left]
        -- the parameter-only arguments lie in a center ball
        have hord : complexify (zOrd N (fun i => x (Fin.castAdd 2 i))) ∈
            closedBall (0 : ComplexSpace _) (zM N) := by
          rw [mem_closedBall, dist_zero_right]
          refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hK.1)).2 fun i => ?_
          have h := norm_le_pi_norm (complexify (seedArgs (zOrd N) (fun i => x (Fin.castAdd 2 i))
            (zY N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1) (zoneV N x)))
            (Fin.castAdd 1 (Fin.castAdd N.profiles.count i))
          simp only [seedArgs, complexify, Fin.append_left] at h
          simpa [complexify] using h.trans hK.1
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hord)
        have hv := zp.2.1
        obtain ⟨b, hb⟩ := exists_zone_grid_index hw (v := zoneV N x)
          (by linarith [(abs_le.mp hv).1]) (by linarith [(abs_le.mp hv).2])
        refine mem_iUnion.mpr ⟨e (i, b), subset_closure ?_⟩
        show x ∈ U (e.symm (e (i, b))).1 (e.symm (e (i, b))).2
        rw [Equiv.symm_apply_apply]
        refine ⟨⟨hxQ, (complexify_mem_ball_iff _ _ hρb).mp hi⟩, ?_, ?_⟩
        · show vb b - w < (Zp.coordinate x).2
          rw [hcoord]; show (1 / 2 + ((b : ℕ) : ℝ) * w) - w < zoneV N x
          linarith [(abs_lt.mp hb).1]
        · show (Zp.coordinate x).2 < vb b + w
          rw [hcoord]; show zoneV N x < (1 / 2 + ((b : ℕ) : ℝ) * w) + w
          linarith [(abs_lt.mp hb).2] }
  refine hasLaterFrame_of_subdivision D fun k => ?_
  show HasLaterFrame (W (e.symm k).1 (e.symm k).2) ε
  set i := (e.symm k).1
  set b := (e.symm k).2
  by_cases hne : ∃ x₀, x₀ ∈ (W i b).region
  swap
  · exact empty_piece_later_frame ε fun x hx => hne ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ := hne
  -- the center of the piece and its room
  set C : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + N.profiles.count + 1) :=
    Fin.append (Fin.append (oc i) (0 : ComplexSpace N.profiles.count))
      (fun _ : Fin 1 => ((vb b : ℝ) : ℂ)) with hCdef
  have hnear : ∀ x ∈ (W i b).region,
      complexify (seedArgs (zOrd N) (fun i => x (Fin.castAdd 2 i))
        (zY N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1) (zoneV N x)) ∈ ball C ρb ∧
      |zoneV N x - vb b| < w := by
    intro x hx
    obtain ⟨⟨hxQ, hxc⟩, hlo, hhi⟩ := hx
    obtain ⟨hcoord, -, hY, -⟩ := hpt x hxQ
    have hlo' : vb b - w < zoneV N x := by
      have : vb b - w < (Zp.coordinate x).2 := hlo
      rwa [hcoord] at this
    have hhi' : zoneV N x < vb b + w := by
      have : (Zp.coordinate x).2 < vb b + w := hhi
      rwa [hcoord] at this
    have hvw : |zoneV N x - vb b| < w := by rw [abs_lt]; constructor <;> linarith
    refine ⟨complexify_append3_mem_ball _ _ _ (oc i) (vb b) hρb
      ((complexify_mem_ball_iff _ _ hρb).mpr hxc) (lt_of_lt_of_le hY (min_le_right _ _))
      (lt_of_lt_of_le hvw (min_le_right _ _)), hvw⟩
  have hroom : ball C (16 * ρb) ⊆ (zField N).domain := by
    intro y hy
    apply hthick
    have hK := (hpt x₀ hx₀.1.1).2.2.2
    refine Metric.mem_cthickening_of_dist_le y _ δK (zK N) hK ?_
    have h1 := (hnear x₀ hx₀).1
    rw [mem_ball] at hy h1
    have := dist_triangle y C (complexify (seedArgs (zOrd N) (fun i => x₀ (Fin.castAdd 2 i))
      (zY N (fun i => x₀ (Fin.castAdd 2 i)) (P.coordinate x₀).1) (zoneV N x₀)))
    rw [dist_comm C] at this
    linarith
  -- the prepared simple-root box
  have hZp_atlas : Zp.HasLiteralChartAtlas :=
    hatlas.of_state_mul_scaling (show Zp.region ⊆ P.region from subset_rfl)
      (zoneU N) (annulusResonantWeight N)
      (fun x hx => zonePiece_coordinate N hN hR hx)
  obtain ⟨R⟩ := hseed (W i b) (hZp_atlas.mono_eq (fun x hx => hQP (hUQ i b hx)) rfl)
    C hroom (vb b) (zOrd N)
    (fun _ => |((annulusResonantWeight N : ℚ) : ℝ)|) 0 (fun _ => rfl) (zOrd_definable N hN)
    (zCoef_definable N hN) (fun x hx => by
      obtain ⟨hcoord, zp, hY, -⟩ := hpt x hx.1.1
      obtain ⟨hball, hvw⟩ := hnear x hx
      have hcW : (W i b).coordinate x = ((P.coordinate x).1, zoneV N x) := hcoord
      have hq : 0 < |((annulusResonantWeight N : ℚ) : ℝ)| := by
        rw [abs_pos]; intro h; apply hR; rw [hRr, resonantRate_eq_neg_weight, h, neg_zero]
      rw [hcW]
      refine ⟨hq, hball, lt_of_lt_of_le hvw (min_le_left _ _),
        lt_of_lt_of_le hY (min_le_left _ _), zp.2.2.2.1.trans hκs, zp.2.2.2.2, ?_⟩
      have hs : (W i b).scalar (fun i => x (Fin.castAdd 2 i)) ((P.coordinate x).1, zoneV N x) =
          Zp.scalar (fun i => x (Fin.castAdd 2 i)) (Zp.coordinate x) := by rw [hcoord]; rfl
      rw [hs, zp.2.2.1]
      simp only [Rat.cast_zero]
      rw [show Real.rpow (P.coordinate x).1 0 = 1 from Real.rpow_zero _, mul_one]
      rfl)
  obtain ⟨F, hF⟩ := prepared_root_box_later_frame one_pos R
  exact ⟨F, fun η hη hηε => hF η hη (hηε.trans (by linarith))⟩

#print axioms annulus_zone_root_box

end Hilbert16.TerminalModels
