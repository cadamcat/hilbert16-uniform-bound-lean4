import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Endpoint
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.FarAbsorption
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.GapAbsorption
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Numerics
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.ReferenceBounds
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.RowLoss
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.JoinEnvelope
/-! # Modulus domination on dependent prefix rooms -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PrefixLeadModulus
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

set_option maxHeartbeats 2000000 in
/-- The modulus of a retained room scale is negligible against the modulus of an earlier
dependent scale before its first child. Source: `04-calculus.tex:474–477`. -/
theorem dependent_prefix_modulus_small (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ t, ChartTestRooms E (T.test t))
    (r s : Fin m) (hr : r ∉ Set.range F.freeNode)
    (ha : 0 < F.coefficient r s) (hzero : ∀ l, l < s → F.coefficient r l = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun _K H => ∀ t (sign : Bool) (j : Fin m) (z : ℂ),
      r < j → j ≤ s → z ∈ ((T.test t).geometry.room sign j).domain →
      H.Ready (T.test t).path z.re →
      ‖((T.test t).geometry.determination sign j).scale j z‖ ≤
        δ * ‖flagScales E ((T.test t).input z) r‖ := by
  classical
  let a := F.coefficient r s
  have ha0 : 0 < a := ha
  let S := ∑ l, |F.coefficient r l|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let M := max 1 T.commonBound
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have hTM : T.commonBound ≤ M := le_max_right _ _
  have hTC := T.commonBound_positive
  have hM3 : 0 ≤ M ^ 3 := by positivity
  let B := (R.taylorOrder + 2 : ℝ) * T.commonBound
  have hB : 0 < B := by dsimp [B]; positivity
  let W := 1 + S / a
  have hW : 0 < W := by dsimp [W]; positivity
  let κ := a / W
  have hκ : 0 < κ := div_pos ha hW
  let τ := a / (4 * (S + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτS : τ * S ≤ a / 4 := by
    dsimp only [τ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  let D := M + M ^ 3
  have hD : 0 < D := by dsimp [D]; positivity
  let η := min (1 / 10 : ℝ) (1 / (144 * D))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη10 : η ≤ 1 / 10 := min_le_left _ _
  have hηD : 144 * D * η ≤ 1 := by
    have h := min_le_right (1 / 10 : ℝ) (1 / (144 * D))
    have h' := (le_div_iff₀ (by positivity : 0 < 144 * D)).mp h
    change η * (144 * D) ≤ 1 at h'
    nlinarith
  let Anear := 2 * (1 + M) / a
  have hAnear : 0 < Anear := by dsimp [Anear]; positivity
  obtain ⟨Xgap, hXgap1, hXgap⟩ := near_gap_polylog_threshold T.polylogBound
  obtain ⟨Xslow, hXslow1, hXslow⟩ := slow_child_polylog_threshold T.polylogBound
    Anear (M ^ 3) η hAnear (by positivity) hη
  let Afar := 2 * a + M
  have hAfar : 0 < Afar := by dsimp [Afar]; linarith
  let Dfar := Afar + 1
  have hDfar : 0 < Dfar := by dsimp [Dfar]; linarith
  obtain ⟨Yfar, hYfar1, hYfar⟩ := buffered_exp_dominates_sqrt T.bufferBound
    κ B Dfar (1 - Real.log δ) hκ hDfar.le
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u ≥ U, T.geometry_error.value u ≤ η :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds hη))
  obtain ⟨Hratio, hHratio, hratio⟩ := chart_ratio_dominance (C := C) s W hW.le T.geometry_error
  obtain ⟨L, hL1, hlevels⟩ := common_level
    [Xgap, Xslow, Yfar, 4 * M / a, M, 4 * B * M, -Real.log τ,
      2 * (1 - Real.log δ), Real.exp U]
  let H₀ := raiseComparisonThreshold Hratio T.threshold L
  refine ⟨0, H₀, raised_expressions T Hratio hHratio L, ?_⟩
  intro K H _ hH t sign j z hrj hjs hz hready
  let P := (T.test t).path
  let G := (T.test t).geometry
  let Det := G.determination sign j
  let x := P.referenceLog j z.re
  let y := P.referenceLog s z.re
  let Rr := P.referenceLog r z.re
  let g := Rr - x
  let v := |z.im|
  let e := G.error.value z.re
  have hu : G.commonStart < z.re := by
    simpa only [(T.test t).geometry.common_start] using hz.1
  have hpath : P.start < z.re := G.path_start.trans_lt hu
  have hready₀ : H₀.Ready P z.re := fun c hc => hready c (hH c hc)
  have hlog (l : Fin m) : L ≤ P.referenceLog l z.re := raised_ready_log T Hratio hready₀ l
  have hspeed (l : Fin m) : L ≤ P.rate l z.re := raised_ready_speed T Hratio hready₀ l
  have hgap (i l : Fin m) (hil : i < l) :
      L ≤ P.referenceLog i z.re - P.referenceLog l z.re := raised_ready_gap T Hratio hready₀ i l hil
  have hlevel (q : ℝ) (hq : q ∈ [Xgap, Xslow, Yfar, 4 * M / a, M, 4 * B * M,
      -Real.log τ, 2 * (1 - Real.log δ), Real.exp U]) : q ≤ L := hlevels q hq
  have hx1 : 1 ≤ x := hL1.trans (hlog j)
  have hy1 : 1 ≤ y := hL1.trans (hlog s)
  have hx0 : 0 < x := by linarith
  have hg1 : 1 ≤ g := hL1.trans (hgap r j hrj)
  have hgδ : 2 * (1 - Real.log δ) ≤ g :=
    (hlevel _ (by simp)).trans (hgap r j hrj)
  have hrate (l : Fin m) : 0 < P.rate l z.re :=
    G.rates_positive sign l z.re (by rwa [G.common_start])
  have hGM : G.constant ≤ M := (T.geometry_bound t).trans hTM
  have hv0 : 0 ≤ v := abs_nonneg _
  have hve : v * P.rate j z.re ≤ M := by
    have h := (le_div_iff₀ (hrate j)).mp (G.angular_width sign j z hz)
    exact h.trans hGM
  have hv1 : v ≤ 1 := by
    have hfloor := (hlevel M (by simp)).trans (hspeed j)
    have h := G.angular_width sign j z hz
    calc v ≤ G.constant / P.rate j z.re := h
      _ ≤ M / P.rate j z.re := div_le_div_of_nonneg_right hGM (hrate j).le
      _ ≤ 1 := (div_le_one (hrate j)).mpr hfloor
  have hBv : B * v ≤ 1 / 4 := by
    have hfloor := (hlevel (4 * B * M) (by simp)).trans (hspeed j)
    have h := (mul_le_mul_of_nonneg_left hfloor hv0).trans hve
    have hscaled : (B * v) * M ≤ (1 / 4 : ℝ) * M := by nlinarith
    exact le_of_mul_le_mul_right hscaled hM
  have he0 : 0 ≤ e := G.error.nonnegative _
  have heη : e ≤ η := by
    have hlast := hlog P.smallestNode
    rw [P.smallest_log z.re hpath] at hlast
    have hEU : Real.exp U ≤ Real.exp z.re := (hlevel _ (by simp)).trans hlast
    have huU : U ≤ z.re := Real.exp_le_exp.mp hEU
    exact (T.geometry_error_le_of_mem_room hz).trans (hU _ huU)
  have hheight : 0 ≤ signedHeight sign z :=
    (signedHeight_positive_of_nonroot G (j := j) (by have := Fin.lt_def.mp hrj; omega) hz).le
  have hpoly (w : ℝ) (hw : 1 ≤ w) :
      G.constant * w * (1 + Real.log w) ^ G.polylogPower ≤
        M * w * (1 + Real.log w) ^ T.polylogBound := by
    have hb : 1 ≤ 1 + Real.log w := by linarith [Real.log_nonneg hw]
    have hp := pow_le_pow_right₀ hb (T.polylog_bound t)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hGM (by linarith)) hp
      (pow_nonneg (by linarith) _) (mul_nonneg hM.le (by linarith))
  have hxrate : x ≤ M * P.rate j z.re := by
    have hlow := (G.real_rate_bounds sign j j z.re hz.1).1
    have h1 := (div_le_iff₀ G.constant_positive).mp hlow
    have h2 := mul_le_mul_of_nonneg_left hGM (hrate j).le
    change x ≤ _
    nlinarith
  have hvx : v * x ≤ M ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hxrate hv0
    have h2 := mul_le_mul_of_nonneg_left hve hM.le
    nlinarith
  have hchildRate : P.rate s z.re ≤ M * y * (1 + Real.log y) ^ T.polylogBound :=
    (G.real_rate_bounds sign j s z.re hz.1).2.trans (hpoly y hy1)
  have hrealGap : P.rate r z.re - P.rate j z.re ≤
      M * g * (1 + Real.log g) ^ T.polylogBound :=
    (G.real_gap_bounds sign j r j z.re hz.1 hrj).2.trans (hpoly g hg1)
  have hgapChild (l : Fin m) (hsl : s < l) :
      -Real.log τ ≤ P.referenceLog s z.re - P.referenceLog l z.re :=
    (hlevel _ (by simp)).trans (hgap s l hsl)
  have hfloor : T.commonBound ≤ a / 4 * (P.scale s z.re * P.rate s z.re) := by
    have hs := (hlevel (4 * M / a) (by simp)).trans (hspeed s)
    have hs' := (div_le_iff₀ ha).mp hs
    have hsc : 1 ≤ P.scale s z.re := Real.one_le_exp (by change 0 ≤ y; linarith)
    have hp := mul_le_mul_of_nonneg_right hsc (hrate s).le
    have hp' := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ a / 4)
    nlinarith
  obtain ⟨hRlower, hRupper, hbudget⟩ := reference_row_bounds T t r s hr ha hzero hu hτ hτS
    hgapChild hfloor
  change a / 2 * Real.exp y - T.commonBound ≤ Rr at hRlower
  change Rr ≤ 2 * a * Real.exp y + T.commonBound at hRupper
  have hbg := (hrooms t).1 sign j z hz
  have hmargin : (Det.logarithm j z).re ≤ (Det.logarithm r z).re + Real.log δ := by
    have hcurrent := (abs_le.mp (G.angular_real sign j j z le_rfl hz)).2
    have he1 : e ≤ 1 := heη.trans (hη10.trans (by norm_num))
    by_cases hnear : Rr ≤ x ^ 2
    · have hgx : g ≤ x ^ 2 := by dsimp [g]; linarith
      have hq : (1 + Real.log g) ^ T.polylogBound ≤ x :=
        hXgap x ((hlevel _ (by simp)).trans (hlog j)) g hg1 hgx
      have hAexp : Real.exp y ≤ Anear * x ^ 2 := by
        have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
        have hmx := mul_le_mul_of_nonneg_left hx2 hM.le
        dsimp only [Anear]
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        change _ ≤ 2 * (1 + M) * x ^ 2
        nlinarith
      have hb : v * P.rate s z.re ≤ η := by
        have hvdiv : v ≤ M ^ 2 / x := (le_div_iff₀ hx0).mpr hvx
        have hprod := mul_le_mul hvdiv hchildRate (hrate s).le (by positivity)
        have hslow := hXslow x ((hlevel _ (by simp)).trans (hlog j)) y hy1 hAexp
        calc v * P.rate s z.re ≤ M ^ 2 / x * (M * y * (1 + Real.log y) ^ T.polylogBound) := hprod
          _ = M ^ 3 * y * (1 + Real.log y) ^ T.polylogBound / x := by ring
          _ ≤ η := hslow
      have harate : v * P.rate r z.re ≤ D * (1 + g) := by
        have h1 := mul_le_mul_of_nonneg_left hrealGap hv0
        have h2 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ v * M * g)
        have h3 := mul_le_mul_of_nonneg_left hvx (by positivity : 0 ≤ M * g)
        dsimp only [D]
        nlinarith [mul_nonneg hM.le (by linarith : 0 ≤ g)]
      have hhalf := half_gap_loss hg1 hD hη.le hη10 hηD he0 heη
        (mul_nonneg hv0 (hrate r).le) harate (mul_nonneg hv0 (hrate s).le) hb hBv
      have hloss := leading_log_real_loss E T hrooms t hr hjs hzero hz hheight hv1 hbudget
      have hloss' : |(Det.logarithm r z).re - Rr| ≤ g / 2 :=
        hloss.trans (by simpa only [v, P, e, B, G, mul_assoc] using hhalf)
      have hlower := (abs_le.mp hloss').1
      change (Det.logarithm j z).re ≤ _
      dsimp only [x, Rr, e, Det, g] at hcurrent hlower hgδ ⊢
      linarith
    · have hxSquare : x ^ 2 ≤ Afar * Real.exp y := by
        have hexy : 1 ≤ Real.exp y := Real.one_le_exp (by linarith)
        have hMexp := mul_le_mul_of_nonneg_left hexy hM.le
        dsimp only [Afar]
        nlinarith
      have hDsq : Afar ≤ Dfar ^ 2 := by dsimp [Dfar]; nlinarith [sq_nonneg Afar]
      have heqExp : Real.exp y = Real.exp (y / 2) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      have hxSquare' : x ^ 2 ≤ (Dfar * Real.exp (y / 2)) ^ 2 := by
        calc x ^ 2 ≤ Afar * Real.exp y := hxSquare
          _ ≤ Dfar ^ 2 * Real.exp y := mul_le_mul_of_nonneg_right hDsq (Real.exp_pos _).le
          _ = _ := by rw [mul_pow, ← heqExp]
      have hxRoot : x ≤ Dfar * Real.exp (y / 2) :=
        (sq_le_sq₀ hx0.le (by positivity)).mp hxSquare'
      have hratioReady : Hratio.Ready P z.re := raiseComparisonThreshold_ready_base hready₀
      have hweight : W ≤ G.sideWeight := by
        have h := G.dependency_dominance r s ha hzero
        dsimp [W, S, a]
        linarith
      let Z : Fin m → ℂ := fun l => Det.scale l z
      have hpos : ∀ l, s ≤ l → 0 ≤ (Z l).re := by
        intro l hsl
        have hLpos := G.reference_positive sign j l z.re hz.1
        exact (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)).le.trans
          (G.retained_buffer sign j l z (hjs.trans hsl) hz)
      have hrat : ∀ l, s < l → W * (Z l).re ≤ (Z s).re := by
        intro l hsl
        have h := hratio E (T.test t) (hrooms t) hweight
          (fun u hu => T.geometry_error_bound t u ((T.test t).cut_lt_of_commonStart_lt hu).le)
          sign j z hjs hz hratioReady l hsl
        rwa [flagScales_input_eq_scale E (T.test t) hz hbg,
          flagScales_input_eq_scale E (T.test t) hz hbg] at h
      have hrow := row_lower_of_ratio (F.coefficient r) s ha hzero Z hpos hrat
      have hbgBound := controlled_background_norm_le T (r := r) hz hv1
      have hbgLower : -B ≤ (Det.background z r).re :=
        (abs_le.mp ((Complex.abs_re_le_norm _).trans hbgBound)).1
      have hlogLower : κ * (Z s).re - B ≤ (Det.logarithm r z).re := by
        rw [Det.dependency_identity z (G.domain_inside sign j hz) r hr, Complex.add_re]
        dsimp only [κ, W, S, a, Z, BandDetermination.scale] at hrow ⊢
        linarith
      have hpow : (1 + y) ^ G.bufferPower ≤ (1 + y) ^ T.bufferBound :=
        pow_le_pow_right₀ (by linarith) (T.buffer_bound t)
      have hbuffer : Real.exp y / (1 + y) ^ T.bufferBound ≤ (Z s).re := by
        calc Real.exp y / (1 + y) ^ T.bufferBound ≤ Real.exp y / (1 + y) ^ G.bufferPower :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpow
          _ ≤ (Z s).re := G.retained_buffer sign j s z hjs hz
      have hlogLower' : κ * Real.exp y / (1 + y) ^ T.bufferBound - B ≤
          (Det.logarithm r z).re := by
        have h := mul_le_mul_of_nonneg_left hbuffer hκ.le
        rw [← mul_div_assoc] at h
        exact (sub_le_sub_right h B).trans hlogLower
      have hfar := hYfar y ((hlevel _ (by simp)).trans (hlog s))
      dsimp only [x, e, Det] at hcurrent ⊢
      linarith
  rw [flagScales_input_eq_scale E (T.test t) hz hbg]
  rw [BandDetermination.scale, Complex.norm_exp, BandDetermination.scale, Complex.norm_exp]
  calc Real.exp ((Det.logarithm j z).re) ≤
      Real.exp ((Det.logarithm r z).re + Real.log δ) := Real.exp_le_exp.mpr hmargin
    _ = δ * Real.exp ((Det.logarithm r z).re) := by
      rw [Real.exp_add, Real.exp_log hδ]
      ring

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
