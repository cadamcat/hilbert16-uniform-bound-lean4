import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Exponential
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Pointwise
/-!
# The quantitative regime of the contour construction

Finitely many explicit inequalities in the node values `f` and in the gaps
`G` between them suffice for every contour estimate. They hold as soon as all
values and gaps are large, with thresholds depending only on the constants of
the finite request.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

/-- The polylogarithmic weight. -/
def plg (Pw : ℕ) (x : ℝ) : ℝ := (1 + Real.log x) ^ Pw

/-- The ratio of a later real part to an earlier one across a gap `x`. -/
def gapRatio (C : ℝ) (Pw : ℕ) (x : ℝ) : ℝ := 2 * Real.exp (-x) * (1 + 4 * C * x * plg Pw x)

/-- Largeness of one node value. -/
def Qf (m : ℕ) (C w εmin : ℝ) (Pw : ℕ) (f : ℝ) : Prop :=
  100 ≤ f ∧ 1000 * m * w * C * plg Pw f ≤ εmin * f ∧ 66 * (4 * C * plg Pw f) ^ 5 ≤ f ^ 3

/-- Largeness of one gap. It also exceeds the joins of the finite request, which are at most `1 / (4 εmin)`. -/
def Qg (m : ℕ) (C w εmin : ℝ) (Pw : ℕ) (G : ℝ) : Prop :=
  max 10 (2 / εmin) ≤ G ∧ 100 * m * w * gapRatio C Pw G ≤ εmin

theorem one_le_plg {Pw : ℕ} {x : ℝ} (hx : 1 ≤ x) : 1 ≤ plg Pw x :=
  one_le_pow₀ (by have := Real.log_nonneg hx; linarith)

theorem plg_nonneg {Pw : ℕ} {x : ℝ} (hx : 1 ≤ x) : 0 ≤ plg Pw x :=
  le_trans zero_le_one (one_le_plg hx)

theorem plg_mono_pow {P Q : ℕ} (hPQ : P ≤ Q) {x : ℝ} (hx : 1 ≤ x) : plg P x ≤ plg Q x :=
  pow_le_pow_right₀ (by have := Real.log_nonneg hx; linarith) hPQ

theorem plg_mono {Pw : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : plg Pw x ≤ plg Pw y :=
  pow_le_pow_left₀ (by have := Real.log_nonneg hx; linarith)
    (by have := Real.log_le_log (by linarith) hxy; linarith) Pw

theorem gapRatio_nonneg {C : ℝ} (hC : 0 ≤ C) {Pw : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ gapRatio C Pw x := by
  unfold gapRatio
  have := plg_nonneg (Pw := Pw) hx
  positivity

/-- Polylogarithms are eventually below any linear function. -/
theorem eventually_plg_le (A : ℝ) (P : ℕ) : ∀ᶠ x in atTop, A * plg P x ≤ x := by
  have h := Real.tendsto_log_atTop.eventually (Hilbert16.PackageProofs.RetainedContours.eventually_poly_le_exp A P)
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  rwa [Real.exp_log hx0] at hx

theorem eventually_Qf (m : ℕ) {C w εmin : ℝ} (hC : 0 ≤ C) (hε : 0 < εmin) (Pw : ℕ) :
    ∀ᶠ f in atTop, Qf m C w εmin Pw f := by
  have h1 := eventually_plg_le (1000 * m * w * C / εmin) Pw
  have h2 := eventually_plg_le (66 * (4 * C) ^ 5) (5 * Pw)
  filter_upwards [h1, h2, eventually_ge_atTop (100 : ℝ)] with f hf1 hf2 hf3
  refine ⟨hf3, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hf1; linarith
  · have hp : (4 * C * plg Pw f) ^ 5 = (4 * C) ^ 5 * plg (5 * Pw) f := by
      unfold plg; rw [mul_pow, ← pow_mul, mul_comm Pw 5]
    rw [hp, ← mul_assoc]
    have hf1' : (1 : ℝ) ≤ f := by linarith
    calc 66 * (4 * C) ^ 5 * plg (5 * Pw) f ≤ f := hf2
      _ ≤ f ^ 3 := by
        have h1 : f ≤ f * f := le_mul_of_one_le_right (by linarith) hf1'
        have h2 : f * f ≤ f * f * f := le_mul_of_one_le_right (by positivity) hf1'
        calc f ≤ f * f * f := h1.trans h2
          _ = f ^ 3 := by ring

theorem tendsto_gapRatio {C : ℝ} (hC0 : 0 ≤ C) (Pw : ℕ) : Tendsto (gapRatio C Pw) atTop (𝓝 0) := by
  -- `plg Pw x ≤ x ^ Pw` for `x ≥ 1`, and `x ^ (Pw+1) e^{-x} → 0`.
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (Pw + 1)
  have hlim : Tendsto (fun x : ℝ => 2 * (x ^ 0 * Real.exp (-x)) +
      8 * |C| * (x ^ (Pw + 1) * Real.exp (-x))) atTop (𝓝 0) := by
    have := (h0.const_mul 2).add (h1.const_mul (8 * |C|))
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ)) tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact gapRatio_nonneg hC0 hx
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    unfold gapRatio
    have hl : plg Pw x ≤ x ^ Pw := by
      unfold plg
      apply pow_le_pow_left₀ (by have := Real.log_nonneg hx; linarith)
      have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < x); linarith
    have hp := plg_nonneg (Pw := Pw) hx
    have he := Real.exp_pos (-x)
    have hC : C ≤ |C| := le_abs_self C
    have hx0 : 0 ≤ x := by linarith
    have : C * x * plg Pw x ≤ |C| * x ^ (Pw + 1) := by
      rw [pow_succ]
      calc C * x * plg Pw x ≤ |C| * x * plg Pw x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx0) hp
        _ ≤ |C| * x * x ^ Pw := mul_le_mul_of_nonneg_left hl (by positivity)
        _ = |C| * (x ^ Pw * x) := by ring
    simp only [pow_zero, one_mul]
    nlinarith

theorem eventually_Qg (m : ℕ) {C w εmin : ℝ} (hC : 0 ≤ C) (hw : 0 < w) (hε : 0 < εmin)
    (Pw : ℕ) : ∀ᶠ G in atTop, Qg m C w εmin Pw G := by
  have hpos : 0 < εmin / (100 * ((m : ℝ) + 1) * w) := by positivity
  have h := (tendsto_gapRatio hC Pw).eventually (ge_mem_nhds hpos)
  filter_upwards [h, eventually_ge_atTop (10 : ℝ), eventually_ge_atTop (2 / εmin)] with G hG hG10 hG2
  refine ⟨max_le hG10 hG2, ?_⟩
  have hr := gapRatio_nonneg hC (Pw := Pw) (by linarith : (1 : ℝ) ≤ G)
  rw [le_div_iff₀ (by positivity)] at hG
  have : (m : ℝ) * w * gapRatio C Pw G ≤ ((m : ℝ) + 1) * w * gapRatio C Pw G := by
    apply mul_le_mul_of_nonneg_right _ hr
    apply mul_le_mul_of_nonneg_right _ hw.le
    linarith
  nlinarith

/-! ### The regime at one real part -/

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

/-- All node values and gaps are large, and the angular error is small. -/
structure Regime (H : PathEstimates P D N width start) (C : ℝ) (Pw : ℕ) (w εmin : ℝ)
    (u : ℝ) : Prop where
  start_lt : start < u
  err : H.error.value u ≤ 1 / 100
  big : ∀ i, Qf m C w εmin Pw (P.referenceLog i u)
  gap : ∀ i l, i < l → Qg m C w εmin Pw (P.referenceLog i u - P.referenceLog l u)

namespace Regime

variable {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

theorem f_ge (hR : Regime H C Pw w εmin u) (i : Fin m) : 100 ≤ P.referenceLog i u :=
  (hR.big i).1

theorem gap_ge (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i < l) :
    10 ≤ P.referenceLog i u - P.referenceLog l u :=
  (le_max_left _ _).trans (hR.gap i l h).1

theorem ref_lt (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i < l) :
    P.referenceLog l u < P.referenceLog i u := by
  have := hR.gap_ge h; linarith

theorem ref_le (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i ≤ l) :
    P.referenceLog l u ≤ P.referenceLog i u := by
  rcases h.lt_or_eq with h | h
  · exact (hR.ref_lt h).le
  · rw [h]

theorem err_nonneg (_hR : Regime H C Pw w εmin u) : 0 ≤ H.error.value u :=
  H.error.nonnegative u

theorem rate_lower (hR : Regime H C Pw w εmin u) (i : Fin m) :
    P.referenceLog i u / 2 ≤ P.rate i u :=
  (H.first_bounds i u hR.start_lt).1

theorem rate_pos' (hR : Regime H C Pw w εmin u) (i : Fin m) : 0 < P.rate i u := by
  have := hR.rate_lower i; have := hR.f_ge i; linarith

theorem rate_upper (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C) (hP : H.polylogPower ≤ Pw)
    (i : Fin m) : P.rate i u ≤ C * P.referenceLog i u * plg Pw (P.referenceLog i u) := by
  have h := (H.first_bounds i u hR.start_lt).2
  have hf : 1 ≤ P.referenceLog i u := by have := hR.f_ge i; linarith
  have h1 : (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower ≤ plg Pw (P.referenceLog i u) :=
    plg_mono_pow hP hf
  have h0 : 0 ≤ (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower := by
    have := Real.log_nonneg hf; positivity
  calc P.rate i u ≤ H.constant * P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower := h
    _ ≤ C * P.referenceLog i u * plg Pw (P.referenceLog i u) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hC (by linarith)) h1 h0
      have := H.constant_positive; nlinarith

theorem rate_lt (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i < l) :
    P.rate l u < P.rate i u :=
  H.rate_order i l u h hR.start_lt

theorem rate_le (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i ≤ l) :
    P.rate l u ≤ P.rate i u := by
  rcases h.lt_or_eq with h | h
  · exact (hR.rate_lt h).le
  · rw [h]

theorem gap_rate_lower (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i < l) :
    (P.referenceLog i u - P.referenceLog l u) / 2 ≤ P.rate i u - P.rate l u :=
  (H.gaps i l u h hR.start_lt).1

theorem gap_rate_upper (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) {i l : Fin m} (h : i < l) :
    P.rate i u - P.rate l u ≤ C * (P.referenceLog i u - P.referenceLog l u) *
      plg Pw (P.referenceLog i u - P.referenceLog l u) := by
  have hg := (H.gaps i l u h hR.start_lt).2
  have hG : 1 ≤ P.referenceLog i u - P.referenceLog l u := by
    have := hR.gap_ge h; linarith
  have h1 := plg_mono_pow (x := P.referenceLog i u - P.referenceLog l u) hP hG
  have h0 : 0 ≤ (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ H.polylogPower := by
    have := Real.log_nonneg hG; positivity
  calc P.rate i u - P.rate l u ≤ H.constant * (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ H.polylogPower := hg
    _ ≤ _ := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hC (by linarith)) h1 h0
      have := H.constant_positive; nlinarith

/-- The polylogarithmic factor of the rate is at least one half. -/
theorem half_le_plg (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C) (hP : H.polylogPower ≤ Pw)
    (i : Fin m) : 1 / 2 ≤ C * plg Pw (P.referenceLog i u) := by
  have low := hR.rate_lower i
  have high := hR.rate_upper hC hP i
  have hf := hR.f_ge i
  have h : P.referenceLog i u * (1 / 2) ≤ P.referenceLog i u * (C * plg Pw (P.referenceLog i u)) := by
    calc P.referenceLog i u * (1 / 2) = P.referenceLog i u / 2 := by ring
      _ ≤ C * P.referenceLog i u * plg Pw (P.referenceLog i u) := low.trans high
      _ = _ := by ring
  exact le_of_mul_le_mul_left h (by linarith)

/-- The least join pays the polylogarithmic factor. -/
theorem plg_le (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C) (hP : H.polylogPower ≤ Pw)
    (hwt : 2 ≤ w) (i : Fin m) :
    2000 * (C * plg Pw (P.referenceLog i u)) ≤ εmin * P.referenceLog i u := by
  have half := hR.half_le_plg hC hP i
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos i
  have big : (2000 : ℝ) ≤ 1000 * m * w := by nlinarith
  calc 2000 * (C * plg Pw (P.referenceLog i u)) ≤ 1000 * m * w * (C * plg Pw (P.referenceLog i u)) :=
        mul_le_mul_of_nonneg_right big (by linarith)
    _ = 1000 * m * w * C * plg Pw (P.referenceLog i u) := by ring
    _ ≤ _ := (hR.big i).2.1

theorem εmin_pos (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C) (hP : H.polylogPower ≤ Pw)
    (hwt : 2 ≤ w) (i : Fin m) : 0 < εmin := by
  have h := hR.plg_le hC hP hwt i
  have half := hR.half_le_plg hC hP i
  have hf := hR.f_ge i
  by_contra! neg
  have : εmin * P.referenceLog i u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg neg (by linarith)
  linarith

/-- A join of the finite request is small against every rate. -/
theorem join_le_rate (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C) (hP : H.polylogPower ≤ Pw)
    (hwt : 2 ≤ w) {ε : ℝ} (hε : 4 * ε * εmin ≤ 1) (i : Fin m) : 2000 * ε ≤ P.rate i u := by
  have h := hR.plg_le hC hP hwt i
  have half := hR.half_le_plg hC hP i
  have positive := hR.εmin_pos hC hP hwt i
  have low := hR.rate_lower i
  have paid : εmin * (4000 * ε) ≤ εmin * P.referenceLog i u := by
    calc εmin * (4000 * ε) = 1000 * (4 * ε * εmin) := by ring
      _ ≤ 1000 := by linarith
      _ ≤ _ := by linarith
  have := le_of_mul_le_mul_left paid positive
  linarith

/-- A join of the finite request is small against every gap. -/
theorem join_le_gap (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C) (hP : H.polylogPower ≤ Pw)
    (hwt : 2 ≤ w) {ε : ℝ} (hε : 4 * ε * εmin ≤ 1) {i l : Fin m} (h : i < l) :
    8 * ε ≤ P.referenceLog i u - P.referenceLog l u := by
  have positive := hR.εmin_pos hC hP hwt i
  refine le_trans ?_ ((le_max_right _ _).trans (hR.gap i l h).1)
  rw [le_div_iff₀ positive]
  linarith

/-- A join of the finite request is small against the upper bound of every gap of the rates. -/
theorem join_le_gap_rate (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C) (hP : H.polylogPower ≤ Pw)
    (hwt : 2 ≤ w) {ε : ℝ} (hε : 4 * ε * εmin ≤ 1) {i l : Fin m} (h : i < l) :
    4 * ε ≤ C * (P.referenceLog i u - P.referenceLog l u) * plg Pw (P.referenceLog i u - P.referenceLog l u) := by
  linarith [hR.join_le_gap hC hP hwt hε h, hR.gap_rate_lower h, hR.gap_rate_upper hC hP h]

end Regime

/-- Joins below one half satisfy the bound against the least join. -/
theorem join_of_half {ε εmin : ℝ} (positive : 0 < εmin) (least : εmin ≤ 1 / 2) (half : ε ≤ 1 / 2) :
    4 * ε * εmin ≤ 1 := by
  nlinarith [mul_le_mul_of_nonneg_right half positive.le]

end Hilbert16.PackageProofs.RetainedContours
