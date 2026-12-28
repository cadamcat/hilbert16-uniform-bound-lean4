import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Bounds
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Interval
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.MixedLayers.Weighted.Pending.WindowPeriodCounting
import Hilbert16.SafeColumns.CollarWindow
import Hilbert16.SafeColumns.Collars
import Hilbert16.SafeColumns.Columns
/-! # Common safe columns of finitely many real sweeps along a ready interval

The real-line core of the safe columns along slow real curves. Finitely many real functions on a ready interval of a
member of a controlled family, each with a lattice (offset and positive period), large value and speed, curvature
`|x''/x'²| ≤ C/x`, and speed at most `C` times the scale and rate of its owner band, have a common column in the
interval at which every function is `2δ`-safe from its lattice, and at which every function owned by an active
exceptional band stays `2δ`-safe on the entering window of that band. The detuning `δ` depends on the periods only;
the value and speed floors and the threshold are chosen after the interval length and the window constant. The
threshold adds to any rate-gap threshold only logarithm floors, so it stays a rate-gap threshold.

The column is chosen in the interval, the windows are controlled on the interval enlarged by its length on both
sides: an active window of the owner band around a column of the interval stays in the enlarged interval, where the
function moves on it by at most half the detuning (`collar_change_owner`, the argument of
`FamilyCommonSafeColumns.collar_change` with the owner and the constant given).
Source: `02-flags.tex:842–917`; `03-separation.tex:149–172`; `08-mixed.tex:579–644,1285–1297`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CurveColumns

open Set Filter Hilbert16.Blueprint Hilbert16.SafeColumns Hilbert16.Blueprint.FamilyCommonSafeColumns

/-- A column in the middle half keeps each active window of the owner band inside the controlled interval, where a
function whose speed is controlled by the owner's scale and rate moves by at most half the detuning. -/
theorem collar_change_owner {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι) (Cst : ℝ) (j : Fin m)
    (G C δ L F₀ D₀ : ℝ)
    (hG : 0 < G) (hGT : T.commonBound ≤ G) (hGS : Cst ≤ G)
    (hC : 0 ≤ C) (hF₀7 : ∀ y, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2))
    (hF₀D : D₀ ≤ Real.exp (F₀ / 2))
    (hDspec : ∀ D, D₀ ≤ D → 1 ≤ D ∧ G < D ∧
      2 * C * G * Real.exp T.startFloor * D * Real.exp (-D) ≤ L / 4 ∧
      (4 * G ^ 2 * C * Real.exp T.startFloor * 2 ^ (T.polylogBound + 1)) *
        (D ^ (T.polylogBound + 2) * Real.exp (-D)) ≤ 1 ∧
      (4 * G ^ 3 * Real.exp 1 * C * Real.exp T.startFloor * 2 ^ (T.polylogBound + 1)) *
        (D ^ (T.polylogBound + 4) * Real.exp (-D)) ≤ δ / 2)
    (i : ι) (a u : ℝ) (hstart : (T.test i).geometry.commonStart < a)
    (hu : u ∈ Icc (a + L / 4) (a + L / 4 + L / 2)) (hL : 0 < L)
    (hfF₀ : F₀ ≤ (T.test i).path.referenceLog j u)
    (herror : ∀ s ∈ Icc a (a + L), (T.test i).geometry.error.value s ≤ 1)
    (x : ℝ → ℝ) (hx : Differentiable ℝ x)
    (hxpos : ∀ s ∈ Icc a (a + L), 0 < deriv x s)
    (hslope : ∀ s ∈ Icc a (a + L), deriv x s ≤
      Cst * (T.test i).path.scale j s * (T.test i).path.rate j s)
    (hj : 0 < j.val)
    (hactive : (T.test i).path.scale j u /
      Real.rpow ((T.test i).path.referenceLog j u)
        ((T.test i).geometry.sidePower + 3) < (T.test i).path.enteringExceptional j)
    (t : ℝ) (ht : (T.test i).geometry.commonStart < t)
    (hwin : |(T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ t -
      (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
        C * Real.log (2 + (T.test i).path.enteringExceptional j)) :
    t ∈ Icc a (a + L) ∧ |x t - x u| ≤ δ / 2 := by
  let P := (T.test i).path
  let geo := (T.test i).geometry
  let p : Fin m := ⟨j.val - 1, by omega⟩
  let D := P.enteringExceptional j
  let f := P.referenceLog j u
  have huI : u ∈ Icc a (a + L) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hus : geo.commonStart < u := hstart.trans_le huI.1
  have hroom : ∀ s, geo.commonStart < s → (geo.room true j).start < s := by
    intro s hs
    rwa [geo.common_start]
  have hf1 : 1 < f := geo.reference_positive true j j u (hroom u hus)
  have hreal := geo.real_rate_bounds true j j u (hroom u hus)
  have hlog0 : 0 ≤ 1 + Real.log f := by have := Real.log_nonneg hf1.le; linarith
  have hpolylog : (1 + Real.log f) ^ geo.polylogPower ≤
      (1 + Real.log f) ^ T.polylogBound :=
    pow_le_pow_right₀ (by have := Real.log_nonneg hf1.le; linarith) (T.polylog_bound i)
  have hgeoG : geo.constant ≤ G := (T.geometry_bound i).trans hGT
  have hΛf : P.rate j u ≤ G * f * (1 + Real.log f) ^ T.polylogBound := by
    calc P.rate j u ≤ geo.constant * f * (1 + Real.log f) ^ geo.polylogPower := hreal.2
      _ ≤ G * f * (1 + Real.log f) ^ T.polylogBound := by gcongr
  have hK : geo.sidePower + 3 ≤ 7 := by linarith [geo.sidePower_upper]
  have hactive' : Real.exp f / Real.rpow f (geo.sidePower + 3) < D := hactive
  obtain ⟨hDf, hfu, hf2D⟩ := exceptional_controls_owner hf1.le hfF₀ hF₀7 hK hactive'
  have hDD₀ : D₀ ≤ D := hF₀D.trans (le_of_lt (lt_of_le_of_lt
    (Real.exp_le_exp.mpr (by linarith)) hDf))
  obtain ⟨hD1, hGD, hWsmall, hsmall, hmoveSmall⟩ := hDspec D hDD₀
  have hΛu : P.rate j u ≤ G * (2 * D) ^ (T.polylogBound + 1) := by
    have hlog : 1 + Real.log f ≤ f := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < f); linarith
    calc P.rate j u ≤ G * f * (1 + Real.log f) ^ T.polylogBound := hΛf
      _ ≤ G * f * f ^ T.polylogBound := by gcongr
      _ = G * f ^ (T.polylogBound + 1) := by ring
      _ ≤ G * (2 * D) ^ (T.polylogBound + 1) := by gcongr
  have hrefj := differentiable_and_deriv (P.referenceLog_smooth j)
  have hrefp := differentiable_and_deriv (P.referenceLog_smooth p)
  have hspeed : ∀ s, geo.commonStart < s →
      Real.exp D * Real.exp (-T.startFloor) / G ≤ P.rate p s := by
    intro s hs
    have hgc : geo.constant < D := hgeoG.trans_lt hGD
    have h1 := geo.exceptional_large_speed true j hj s (hroom s hs) hgc
    have hfloor := T.start_floor i true j hj
    rw [geo.common_start] at hfloor
    have hexp : Real.exp (-T.startFloor) ≤ Real.exp (s - P.anchor) := by
      apply Real.exp_le_exp.mpr
      linarith
    calc Real.exp D * Real.exp (-T.startFloor) / G
        ≤ Real.exp D * Real.exp (s - P.anchor) / geo.constant := by
          apply div_le_div₀ (by positivity) (by gcongr) geo.constant_positive hgeoG
      _ ≤ P.rate p s := h1
  let W := 2 * C * G * Real.exp T.startFloor * D * Real.exp (-D)
  have htu : |t - u| ≤ W := by
    have hc : 0 < Real.exp D * Real.exp (-T.startFloor) / G := by positivity
    have h1 := mul_abs_sub_le_of_le_deriv hrefp.1 (s0 := min u t)
      (fun s hs => hspeed s (lt_of_lt_of_le (lt_min hus ht) hs)) hc.le
      (min_le_left _ _) (min_le_right _ _)
    have hlog : Real.log (2 + D) ≤ 2 * D := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + D by linarith)
      linarith
    have h2 : Real.exp D * Real.exp (-T.startFloor) / G * |t - u| ≤ C * (2 * D) :=
      h1.trans (hwin.trans (mul_le_mul_of_nonneg_left hlog hC))
    have heq : W = C * (2 * D) / (Real.exp D * Real.exp (-T.startFloor) / G) := by
      dsimp [W]
      rw [Real.exp_neg, Real.exp_neg]
      field_simp
    rw [heq, le_div_iff₀ hc]
    linarith
  have htI : t ∈ Icc a (a + L) := by
    have hb := abs_le.mp (htu.trans hWsmall)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨htI, ?_⟩
  have hmove := collar_sweep_change_on_Icc (x := x)
    (Fj := P.referenceLog j) (Fp := P.referenceLog p) (s0 := a) (s1 := a + L)
    (G := G) (B := T.startFloor) (Cw := C) (D := D) (u := u) (t := t)
    (P := T.polylogBound) hx hrefj.1 hrefj.2 hrefp.1 hG hC hD1
    (fun s hs => by
      have hrate := geo.rates_positive true j s (hroom s (hstart.trans_le hs.1))
      exact (hslope s hs).trans (by
        change Cst * Real.exp (P.referenceLog j s) * P.rate j s ≤
          G * Real.exp (P.referenceLog j s) * P.rate j s
        gcongr))
    hxpos
    (fun s hs => geo.rates_positive true j s (hroom s (hstart.trans_le hs.1)))
    (fun s hs => by
      have h1 := geo.second_rate_small true j j s (hroom s (hstart.trans_le hs.1))
      have h2 := herror s hs
      have h3 : 0 ≤ (P.rate j s) ^ 2 := sq_nonneg _
      have h4 : geo.error.value s * (P.rate j s) ^ 2 ≤ (P.rate j s) ^ 2 := by nlinarith
      exact h1.trans h4)
    (fun s hs => hspeed s (hstart.trans_le hs.1)) huI htI hfu hΛu hwin
    (by
      calc 2 * (G * (2 * D) ^ (T.polylogBound + 1)) *
            (2 * C * G * Real.exp T.startFloor * D * Real.exp (-D))
          = (4 * G ^ 2 * C * Real.exp T.startFloor * 2 ^ (T.polylogBound + 1)) *
              (D ^ (T.polylogBound + 2) * Real.exp (-D)) := by ring
        _ ≤ 1 := hsmall)
  refine hmove.trans ?_
  calc G * (Real.exp 1 * D ^ 2) * (2 * (G * (2 * D) ^ (T.polylogBound + 1))) *
        (2 * C * G * Real.exp T.startFloor * D * Real.exp (-D))
      = (4 * G ^ 3 * Real.exp 1 * C * Real.exp T.startFloor * 2 ^ (T.polylogBound + 1)) *
          (D ^ (T.polylogBound + 4) * Real.exp (-D)) := by ring
    _ ≤ δ / 2 := hmoveSmall

/-- **Common safe columns of finitely many real sweeps.** For the periods of finitely many lattices, a constant, an
interval length and a window constant, there are value and speed floors such that every rate-gap threshold extends to
a rate-gap threshold with the following property. On every ready interval `[a - L, a + 2L]` after the common start of
a member, finitely many real functions with these floors, curvature `|x''/x'²| ≤ C/x` and speed at most `C` times the
scale and rate of their owner bands have a column `u ∈ [a, a + L]` at which every function is `2δ`-safe from its
lattice, and on the entering window of every active exceptional band `j` about `u` every function owned by `j` is
`2δ`-safe; here `δ` is any number up to three quarters of the detuning of the periods.
Source: `02-flags.tex:842–917`; `03-separation.tex:149–172`; `08-mixed.tex:579–644,1285–1297`. -/
theorem exists_common_columns {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι) {r : ℕ}
    (offset period : Fin r → ℝ) (owner : Fin r → Fin m) (hper : ∀ c, 0 < period c) (Cst : ℝ)
    (hCst : 0 ≤ Cst) {δ : ℝ} (hδ : δ ≤ 3 / 4 * detuning period) (len Cw : ℝ) (hlen : 0 < len)
    (hCw : 0 ≤ Cw) :
    ∃ X V : ℝ, ∀ H₁ : RateThreshold m, (∀ e ∈ H₁.comparisons, RateGapExpression e.1) →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
        (∀ i u, H.Ready (T.test i).path u → H₁.Ready (T.test i).path u) ∧
        ∀ i (a : ℝ) (x : Fin r → ℝ → ℝ), (T.test i).geometry.commonStart < a - len / 2 →
          (∀ u ∈ Icc (a - len / 2) (a + 3 * len / 2), H.Ready (T.test i).path u) →
          (∀ c, Differentiable ℝ (x c)) → (∀ c, Differentiable ℝ (deriv (x c))) →
          (∀ c u, u ∈ Icc (a - len / 2) (a + 3 * len / 2) → X ≤ x c u ∧ V ≤ deriv (x c) u ∧
            |deriv (deriv (x c)) u / deriv (x c) u ^ 2| ≤ Cst / x c u ∧
            deriv (x c) u ≤ Cst * (T.test i).path.scale (owner c) u * (T.test i).path.rate (owner c) u) →
          ∃ u ∈ Icc a (a + len), (∀ c (q : ℤ), 2 * δ ≤ |x c u - (offset c + period c * q)|) ∧
            ∀ (j : Fin m) (hj : 0 < j.val),
              (T.test i).path.scale j u /
                  Real.rpow ((T.test i).path.referenceLog j u) ((T.test i).geometry.sidePower + 3) <
                (T.test i).path.enteringExceptional j →
              ∀ v, (T.test i).geometry.commonStart < v →
                |(T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ v -
                    (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
                  Cw * Real.log (2 + (T.test i).path.enteringExceptional j) →
                ∀ c, owner c = j → v ∈ Icc (a - len / 2) (a + 3 * len / 2) ∧
                  ∀ q : ℤ, 2 * δ ≤ |x c v - (offset c + period c * q)| := by
  classical
  obtain ⟨hδ₁, _, hδ₁h⟩ := detuning_spec period hper
  set δ₁ := detuning period with hδ₁def
  let G := max (Cst + 1) T.commonBound
  have hGS : Cst ≤ G := (by linarith : Cst ≤ Cst + 1).trans (le_max_left _ _)
  have hGT : T.commonBound ≤ G := le_max_right _ _
  have hG : 0 < G := T.commonBound_positive.trans_le hGT
  obtain ⟨F₀, D₀, _, hF₀7, hF₀D, hDspec⟩ :=
    exists_collar_bounds G T.startFloor Cw δ₁ (2 * len) T.polylogBound hδ₁ (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let X : ℝ := 1 + G * (∑ c, period c) / Real.log 2
  have hsum : ∀ c, period c ≤ ∑ c, period c := fun c =>
    Finset.single_le_sum (f := period) (fun c _ => (hper c).le) (Finset.mem_univ c)
  have hX : 0 < X := by
    have : 0 ≤ G * (∑ c, period c) / Real.log 2 :=
      div_nonneg (mul_nonneg hG.le (Finset.sum_nonneg fun c _ => (hper c).le)) hlog2.le
    dsimp only [X]
    linarith
  have hXh : ∀ c, Cst * period c ≤ X * Real.log 2 := by
    intro c
    have hexpr : X * Real.log 2 = Real.log 2 + G * ∑ c, period c := by
      dsimp only [X]
      field_simp
    rw [hexpr]
    calc Cst * period c ≤ G * period c := mul_le_mul_of_nonneg_right hGS (hper c).le
      _ ≤ G * ∑ c, period c := mul_le_mul_of_nonneg_left (hsum c) hG.le
      _ ≤ Real.log 2 + G * ∑ c, period c := by linarith
  let M : ℝ := 1 + 32 * ((r : ℝ) + 1) * δ₁ / len
  have hM : 0 < M := by dsimp only [M]; positivity
  have hML : 32 * ((r : ℝ) + 1) * δ₁ ≤ M * len := by
    have : M * len = len + 32 * ((r : ℝ) + 1) * δ₁ := by
      dsimp only [M]
      field_simp
    linarith
  refine ⟨X, M, fun H₁ hH₁ => ?_⟩
  obtain ⟨U, hU⟩ := eventually_atTop.mp (T.geometry_error.tends_zero.eventually (ge_mem_nhds one_pos))
  let Z := max F₀ (Real.exp U)
  let H : RateThreshold m :=
    ⟨H₁.comparisons ++ (List.finRange m).map fun j => (RateExpression.logarithm j, Z)⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₁ e he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact Or.inl ⟨j, rfl⟩
  · intro i u hu e he
    exact hu e (List.mem_append_left _ he)
  intro i a x hstart hready hdiff hdiff' hdata
  have hlogs : ∀ s ∈ Icc (a - len / 2) (a + 3 * len / 2), ∀ j, Z ≤ (T.test i).path.referenceLog j s := by
    intro s hs j
    have h := hready s hs (RateExpression.logarithm j, Z)
      (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    simpa only [RateExpression.eval] using h
  have hlate : ∀ s ∈ Icc (a - len / 2) (a + 3 * len / 2), U ≤ s := by
    intro s hs
    have hPs : (T.test i).path.start < s :=
      (T.test i).geometry.path_start.trans_lt (hstart.trans_le hs.1)
    have hc := (le_max_right F₀ (Real.exp U)).trans (hlogs s hs (T.test i).path.smallestNode)
    rw [(T.test i).path.smallest_log s hPs] at hc
    exact Real.exp_le_exp.mp hc
  have hbig : ∀ s ∈ Icc (a - len / 2) (a - len / 2 + 2 * len), s ∈ Icc (a - len / 2) (a + 3 * len / 2) :=
    fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have herror : ∀ s ∈ Icc (a - len / 2) (a - len / 2 + 2 * len),
      (T.test i).geometry.error.value s ≤ 1 := by
    intro s hs
    exact (T.geometry_error_bound i s
      ((T.test i).cut_lt_of_commonStart_lt (hstart.trans_le hs.1)).le).trans (hU s (hlate s (hbig s hs)))
  have hsub : Icc a (a + len) ⊆ Icc (a - len / 2) (a + 3 * len / 2) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨u, hu, hdet⟩ := Hilbert16.MixedLayers.exists_window_detuned_column x offset period a len δ₁ M X Cst
    hlen hδ₁ hM hX hCst hδ₁h hML hXh hdiff hdiff'
    (fun c s hs => (hdata c s (hsub hs)).1) (fun c s hs => (hdata c s (hsub hs)).2.1)
    (fun c s hs => (hdata c s (hsub hs)).2.2.1)
  refine ⟨u, hu, fun c q => by linarith [hdet c q], ?_⟩
  intro j hj hactive v hv hwin c hown
  have hu' : u ∈ Icc ((a - len / 2) + 2 * len / 4) ((a - len / 2) + 2 * len / 4 + 2 * len / 2) :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨hvI, hmove⟩ := collar_change_owner T Cst j G Cw δ₁ (2 * len) F₀ D₀ hG hGT hGS hCw hF₀7 hF₀D hDspec i
    (a - len / 2) u hstart hu' (by positivity) ((le_max_left _ _).trans (hlogs u (hsub hu) j)) herror (x c) (hdiff c)
    (fun s hs => hM.trans_le (hdata c s (hbig s hs)).2.1)
    (fun s hs => by
      have h := (hdata c s (hbig s hs)).2.2.2
      rwa [hown] at h)
    hj hactive v hv hwin
  refine ⟨hbig v hvI, fun q => ?_⟩
  have h1 := hdet c q
  have h2 := abs_sub_le (x c u) (x c v) (offset c + period c * q)
  rw [abs_sub_comm (x c u) (x c v)] at h2
  linarith

#print axioms collar_change_owner
#print axioms exists_common_columns

end Hilbert16.CleanRoom.CurveColumns
