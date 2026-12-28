import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.SourceRatios.BackwardWindows
import Hilbert16.PackageProofs.SourceRatios.GapDynamics
import Hilbert16.PackageProofs.SourceRatios.SourceWindows
/-!
# Bounded-slope real window estimates

Source: 03-separation.tex:535–543,574–630.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Positive adjacent gaps strictly order the reference logarithms. -/
theorem referenceLog_lt_of_adjacent (P : FreePath F) (u : ℝ)
    (h : ∀ (i : Fin m) (hi : i.val + 1 < m), P.referenceLog ⟨i.val + 1, hi⟩ u < P.referenceLog i u)
    {a b : Fin m} (hab : a < b) : P.referenceLog b u < P.referenceLog a u := by
  have key : ∀ n (hn : n < m), a.val < n → P.referenceLog ⟨n, hn⟩ u < P.referenceLog a u := by
    intro n hn han
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_ge a.val n with h' | h'
      · exact (h ⟨n, by omega⟩ hn).trans (ih (by omega) h')
      · have : a = ⟨n, by omega⟩ := Fin.ext (by simp only; omega)
        rw [this]
        exact h ⟨n, by omega⟩ hn
  exact key b.val b.isLt hab

/-- Comparison of `g - log g'` between a ready target and a source in its
window: backward it loses at most `2 r₀ D + log 2`, forward it increases.
Here `g` is the outer adjacent gap and `r₀` the target slope.
Source: 03-separation.tex:574–616. -/
theorem gap_sub_log_speed_window (geometry : AngularGeometry P) {p : Fin m} (hp : 0 < p.val)
    (horder : 2 ≤ geometry.jetOrder) {ua uz D : ℝ} (hD : 0 ≤ D)
    (hua : geometry.commonStart < ua) (hza : geometry.commonStart < uz)
    (hpos : ∀ (i : Fin m) (hi : i.val + 1 < m),
      0 < P.referenceLog i ua - P.referenceLog ⟨i.val + 1, hi⟩ ua)
    (hdrop : P.referenceLog p ua - P.referenceLog p uz ≤ D)
    (hfp : geometry.constant * D + 1 ≤ P.referenceLog p uz)
    (hg1 : 1 ≤ (P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua) *
      Real.exp (-(geometry.constant * D)))
    (hδ : geometry.constant ^ 2 *
          (1 + Real.log (P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua)) ^
            geometry.polylogPower * (geometry.constant * D / P.referenceLog p uz) +
        geometry.constant ^ 2 * (1 + Real.log (P.referenceLog p ua)) ^ geometry.polylogPower *
          (geometry.constant * D / P.referenceLog p uz) ≤ Real.log 2)
    (hbig : ∀ x : ℝ, P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua ≤ x →
      geometry.constant ^ 3 * (1 + Real.log x) ^ geometry.polylogPower ≤ x) :
    (P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua) -
        Real.log (P.rate ⟨p.val - 1, by omega⟩ ua - P.rate p ua) -
        2 * ((P.rate ⟨p.val - 1, by omega⟩ ua - P.rate p ua) / P.rate p ua) * D - Real.log 2 ≤
      (P.referenceLog ⟨p.val - 1, by omega⟩ uz - P.referenceLog p uz) -
        Real.log (P.rate ⟨p.val - 1, by omega⟩ uz - P.rate p uz) := by
  set q : Fin m := ⟨p.val - 1, by omega⟩ with hqdef
  have hqp : q < p := by change p.val - 1 < p.val; omega
  have hC := geometry.constant_positive
  have hgmono := gap_strictMonoOn geometry hqp
  have hfmono := referenceLog_strictMonoOn geometry p
  set g := fun v => P.referenceLog q v - P.referenceLog p v with hg
  set ga := g ua with hga
  have hexp1 : Real.exp (-(geometry.constant * D)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hga1 : 1 ≤ ga := by
    have := mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ ga by nlinarith [Real.exp_pos (-(geometry.constant * D))])
    linarith
  have hspeed (v : ℝ) (hv : geometry.commonStart < v) : 0 < P.rate q v - P.rate p v := by
    have := geometry.real_rate_order true q q p v (by rw [geometry.common_start]; exact hv) hqp
    linarith
  have hrate (v : ℝ) (hv : geometry.commonStart < v) : 0 < P.rate p v :=
    rate_pos_of_commonStart_lt geometry p hv
  have hr0 : 0 ≤ (P.rate q ua - P.rate p ua) / P.rate p ua :=
    div_nonneg (hspeed ua hua).le (hrate ua hua).le
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases le_or_gt ua uz with hfwd | hbwd
  · -- forward
    have hmono := gap_sub_log_speed_le geometry hqp horder hua hfwd (by
      intro v hv
      have hgv : ga ≤ g v := by
        rcases eq_or_lt_of_le hv.1 with h | h
        · rw [← h]
        · exact (hgmono hua (hua.trans h) h).le
      exact ⟨hga1.trans hgv, hbig (g v) hgv⟩)
    have : 0 ≤ 2 * ((P.rate q ua - P.rate p ua) / P.rate p ua) * D := by positivity
    linarith
  · -- backward
    obtain ⟨_, hposz, hgz⟩ := source_window geometry hp hD hua hza hpos hdrop hfp
    have hgz1 : 1 ≤ g uz := hg1.trans (by rw [mul_comm]; simpa [mul_comm] using hgz)
    have hfz : 0 < P.referenceLog p uz := by nlinarith
    have hwin : ua - uz ≤ geometry.constant * D / P.referenceLog p uz := by
      have h := referenceLog_sub_ge geometry p hza hbwd.le
      rw [le_div_iff₀ hfz]
      have h2 : P.referenceLog p uz / geometry.constant * (ua - uz) ≤ D := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hC] at h2
      linarith
    set δ₁ := geometry.constant ^ 2 * (1 + Real.log ga) ^ geometry.polylogPower *
      (geometry.constant * D / P.referenceLog p uz) with hδ₁
    set δ₂ := geometry.constant ^ 2 * (1 + Real.log (P.referenceLog p ua)) ^ geometry.polylogPower *
      (geometry.constant * D / P.referenceLog p uz) with hδ₂
    have hlogga := Real.log_nonneg hga1
    have hfpa1 : 1 ≤ P.referenceLog p ua :=
      (geometry.reference_positive true p p ua (by rw [geometry.common_start]; exact hua)).le
    have hlogfa := Real.log_nonneg hfpa1
    -- stability on the window
    have hstab (v : ℝ) (hv : v ∈ Icc uz ua) :
        Real.log (P.rate q ua - P.rate p ua) - Real.log (P.rate q v - P.rate p v) ≥ -δ₁ ∧
        Real.log (P.rate q ua - P.rate p ua) - Real.log (P.rate q v - P.rate p v) ≤ δ₁ ∧
        Real.log (P.rate p ua) - Real.log (P.rate p v) ≤ δ₂ := by
      have hv0 : geometry.commonStart < v := hza.trans_le hv.1
      have hgv1 : 1 ≤ g v := by
        rcases eq_or_lt_of_le hv.1 with h | h
        · rw [← h]; exact hgz1
        · exact hgz1.trans (hgmono hza hv0 h).le
      have h1 := abs_log_gapSpeed_sub_le geometry hqp horder hv0 hv.2 hgv1
      have h2 := abs_log_rate_sub_le geometry p horder hv0 hv.2
      have hw : ua - v ≤ geometry.constant * D / P.referenceLog p uz := by linarith [hv.1]
      have hw0 : 0 ≤ ua - v := by linarith [hv.2]
      have hc1 : 0 ≤ geometry.constant ^ 2 * (1 + Real.log ga) ^ geometry.polylogPower := by positivity
      have hc2 : 0 ≤ geometry.constant ^ 2 * (1 + Real.log (P.referenceLog p ua)) ^
          geometry.polylogPower := by positivity
      have e1 := mul_le_mul_of_nonneg_left hw hc1
      have e2 := mul_le_mul_of_nonneg_left hw hc2
      refine ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2], by linarith [(abs_le.mp h2).2]⟩
    have hslope (v : ℝ) (hv : v ∈ Icc uz ua) :
        P.rate q v - P.rate p v ≤ 2 * ((P.rate q ua - P.rate p ua) / P.rate p ua) * P.rate p v := by
      have hv0 : geometry.commonStart < v := hza.trans_le hv.1
      obtain ⟨h1, _, h3⟩ := hstab v hv
      have hsum : δ₁ + δ₂ ≤ Real.log 2 := hδ
      have hlog : Real.log (P.rate q v - P.rate p v) ≤
          Real.log (2 * ((P.rate q ua - P.rate p ua) / P.rate p ua) * P.rate p v) := by
        rw [Real.log_mul (mul_pos two_pos (div_pos (hspeed ua hua) (hrate ua hua))).ne'
          (hrate v hv0).ne', Real.log_mul (by norm_num)
          (div_pos (hspeed ua hua) (hrate ua hua)).ne', Real.log_div (hspeed ua hua).ne'
          (hrate ua hua).ne']
        linarith
      exact (Real.log_le_log_iff (hspeed v hv0) (by
        have := hrate v hv0
        have := div_pos (hspeed ua hua) (hrate ua hua)
        positivity)).mp hlog
    have hdropg := gap_drop_le_of_slope geometry (i := q) (l := p) hza hbwd.le hslope
    have hdrop' : 2 * ((P.rate q ua - P.rate p ua) / P.rate p ua) *
        (P.referenceLog p ua - P.referenceLog p uz) ≤
          2 * ((P.rate q ua - P.rate p ua) / P.rate p ua) * D :=
      mul_le_mul_of_nonneg_left hdrop (by positivity)
    obtain ⟨hz1, _, _⟩ := hstab uz ⟨le_rfl, hbwd.le⟩
    have hδ₁le : δ₁ ≤ Real.log 2 := by
      have : 0 ≤ δ₂ := by positivity
      linarith
    change ga - Real.log (P.rate q ua - P.rate p ua) -
        2 * ((P.rate q ua - P.rate p ua) / P.rate p ua) * D - Real.log 2 ≤
      g uz - Real.log (P.rate q uz - P.rate p uz)
    linarith

/-- The window comparison with the gap lower bound obtained by continuity
instead of a Grönwall loss: it suffices that the target gap exceeds the
possible drop `2 r₀ D` by two. Source: 03-separation.tex:574–616. -/
theorem gap_sub_log_speed_window_of_drop (geometry : AngularGeometry P) {p : Fin m}
    (hp : 0 < p.val) (horder : 2 ≤ geometry.jetOrder) {ua uz D : ℝ} (hD : 0 ≤ D)
    (hua : geometry.commonStart < ua) (hza : geometry.commonStart < uz)
    (hpos : ∀ (i : Fin m) (hi : i.val + 1 < m),
      0 < P.referenceLog i ua - P.referenceLog ⟨i.val + 1, hi⟩ ua)
    (hdrop : P.referenceLog p ua - P.referenceLog p uz ≤ D)
    (hfp : geometry.constant * D + 1 ≤ P.referenceLog p uz)
    (hg2 : 2 + 2 * ((P.rate ⟨p.val - 1, by omega⟩ ua - P.rate p ua) / P.rate p ua) * D ≤
      P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua)
    (hδ : geometry.constant ^ 2 *
          (1 + Real.log (P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua)) ^
            geometry.polylogPower * (geometry.constant * D / P.referenceLog p uz) +
        geometry.constant ^ 2 * (1 + Real.log (P.referenceLog p ua)) ^ geometry.polylogPower *
          (geometry.constant * D / P.referenceLog p uz) ≤ Real.log 2)
    (hbig : ∀ x : ℝ, P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua ≤ x →
      geometry.constant ^ 3 * (1 + Real.log x) ^ geometry.polylogPower ≤ x) :
    (P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua) -
        2 * ((P.rate ⟨p.val - 1, by omega⟩ ua - P.rate p ua) / P.rate p ua) * D ≤
      P.referenceLog ⟨p.val - 1, by omega⟩ uz - P.referenceLog p uz ∧
    (P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua) -
        Real.log (P.rate ⟨p.val - 1, by omega⟩ ua - P.rate p ua) -
        2 * ((P.rate ⟨p.val - 1, by omega⟩ ua - P.rate p ua) / P.rate p ua) * D - Real.log 2 ≤
      (P.referenceLog ⟨p.val - 1, by omega⟩ uz - P.referenceLog p uz) -
        Real.log (P.rate ⟨p.val - 1, by omega⟩ uz - P.rate p uz) := by
  set q : Fin m := ⟨p.val - 1, by omega⟩ with hqdef
  have hqp : q < p := by change p.val - 1 < p.val; omega
  have hC := geometry.constant_positive
  have hgmono := gap_strictMonoOn geometry hqp
  have hfmono := referenceLog_strictMonoOn geometry p
  set g := fun v => P.referenceLog q v - P.referenceLog p v with hg
  set ga := g ua with hga
  set r0 := (P.rate q ua - P.rate p ua) / P.rate p ua with hr0def
  have hspeed (v : ℝ) (hv : geometry.commonStart < v) : 0 < P.rate q v - P.rate p v := by
    have := geometry.real_rate_order true q q p v (by rw [geometry.common_start]; exact hv) hqp
    linarith
  have hrate (v : ℝ) (hv : geometry.commonStart < v) : 0 < P.rate p v :=
    rate_pos_of_commonStart_lt geometry p hv
  have hr0 : 0 ≤ r0 := div_nonneg (hspeed ua hua).le (hrate ua hua).le
  have hr0D : 0 ≤ 2 * r0 * D := by positivity
  have hga2 : 2 ≤ ga := by linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases le_or_gt ua uz with hfwd | hbwd
  · have hmono := gap_sub_log_speed_le geometry hqp horder hua hfwd (by
      intro v hv
      have hgv : ga ≤ g v := by
        rcases eq_or_lt_of_le hv.1 with h | h
        · rw [← h]
        · exact (hgmono hua (hua.trans h) h).le
      exact ⟨by linarith, hbig (g v) hgv⟩)
    have hguz : ga ≤ g uz := by
      rcases eq_or_lt_of_le hfwd with h | h
      · rw [← h]
      · exact (hgmono hua (hua.trans h) h).le
    exact ⟨by change ga - 2 * r0 * D ≤ g uz; linarith, by linarith⟩
  · have hfz : 0 < P.referenceLog p uz := by nlinarith
    have hgcont : Continuous g := ((P.referenceLog_smooth q).continuous).sub
      ((P.referenceLog_smooth p).continuous)
    set δ₁ := geometry.constant ^ 2 * (1 + Real.log ga) ^ geometry.polylogPower *
      (geometry.constant * D / P.referenceLog p uz) with hδ₁
    set δ₂ := geometry.constant ^ 2 * (1 + Real.log (P.referenceLog p ua)) ^ geometry.polylogPower *
      (geometry.constant * D / P.referenceLog p uz) with hδ₂
    have hlogga := Real.log_nonneg (by linarith : (1:ℝ) ≤ ga)
    have hfpa1 : 1 ≤ P.referenceLog p ua :=
      (geometry.reference_positive true p p ua (by rw [geometry.common_start]; exact hua)).le
    have hlogfa := Real.log_nonneg hfpa1
    -- on any terminal subwindow where the gap is at least one, the slope stays below `2 r₀`
    have hsub (s : ℝ) (hs : s ∈ Icc uz ua) (hgs : 1 ≤ g s) :
        ga - g s ≤ 2 * r0 * D ∧
          Real.log (P.rate q ua - P.rate p ua) - Real.log (P.rate q s - P.rate p s) ≥ -δ₁ := by
      have hs0 : geometry.commonStart < s := hza.trans_le hs.1
      have hwin : ua - s ≤ geometry.constant * D / P.referenceLog p uz := by
        have h := referenceLog_sub_ge geometry p hza hbwd.le
        rw [le_div_iff₀ hfz]
        have h2 : P.referenceLog p uz / geometry.constant * (ua - uz) ≤ D := by linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hC] at h2
        nlinarith [hs.1]
      have hstab (v : ℝ) (hv : v ∈ Icc s ua) :
          Real.log (P.rate q ua - P.rate p ua) - Real.log (P.rate q v - P.rate p v) ≥ -δ₁ ∧
          Real.log (P.rate p ua) - Real.log (P.rate p v) ≤ δ₂ := by
        have hv0 : geometry.commonStart < v := hs0.trans_le hv.1
        have hgv1 : 1 ≤ g v := by
          rcases eq_or_lt_of_le hv.1 with h | h
          · rw [← h]; exact hgs
          · exact hgs.trans (hgmono hs0 hv0 h).le
        have h1 := abs_log_gapSpeed_sub_le geometry hqp horder hv0 hv.2 hgv1
        have h2 := abs_log_rate_sub_le geometry p horder hv0 hv.2
        have hw : ua - v ≤ geometry.constant * D / P.referenceLog p uz := by linarith [hv.1]
        have hc1 : 0 ≤ geometry.constant ^ 2 * (1 + Real.log ga) ^ geometry.polylogPower := by
          positivity
        have hc2 : 0 ≤ geometry.constant ^ 2 * (1 + Real.log (P.referenceLog p ua)) ^
            geometry.polylogPower := by positivity
        have e1 := mul_le_mul_of_nonneg_left hw hc1
        have e2 := mul_le_mul_of_nonneg_left hw hc2
        exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).2]⟩
      have hslope (v : ℝ) (hv : v ∈ Icc s ua) :
          P.rate q v - P.rate p v ≤ 2 * r0 * P.rate p v := by
        have hv0 : geometry.commonStart < v := hs0.trans_le hv.1
        obtain ⟨h1, h3⟩ := hstab v hv
        have hsum : δ₁ + δ₂ ≤ Real.log 2 := hδ
        have hr0pos : 0 < r0 := div_pos (hspeed ua hua) (hrate ua hua)
        have hlog : Real.log (P.rate q v - P.rate p v) ≤ Real.log (2 * r0 * P.rate p v) := by
          rw [Real.log_mul (mul_pos two_pos hr0pos).ne' (hrate v hv0).ne',
            Real.log_mul (by norm_num) hr0pos.ne', hr0def,
            Real.log_div (hspeed ua hua).ne' (hrate ua hua).ne']
          linarith
        exact (Real.log_le_log_iff (hspeed v hv0) (by
          have := hrate v hv0
          positivity)).mp hlog
      have hdropg := gap_drop_le_of_slope geometry (i := q) (l := p) hs0 hs.2 hslope
      have hdrop' : 2 * r0 * (P.referenceLog p ua - P.referenceLog p s) ≤ 2 * r0 * D := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : P.referenceLog p uz ≤ P.referenceLog p s := by
          rcases eq_or_lt_of_le hs.1 with h | h
          · rw [h]
          · exact (hfmono hza hs0 h).le
        linarith
      exact ⟨by change ga - g s ≤ _; linarith, (hstab s ⟨le_rfl, hs.2⟩).1⟩
    -- the gap stays at least one on the whole window
    have hgz1 : 1 ≤ g uz := by
      by_contra hlt
      have hlt' := not_le.mp hlt
      obtain ⟨v1, hv1, hgv1⟩ := intermediate_value_Icc hbwd.le hgcont.continuousOn
        ⟨hlt'.le, (by linarith : (1:ℝ) ≤ g ua)⟩
      have := (hsub v1 hv1 (by rw [hgv1])).1
      rw [hgv1] at this
      linarith
    obtain ⟨hdropz, hlogz⟩ := hsub uz ⟨le_rfl, hbwd.le⟩ hgz1
    have hδ₁le : δ₁ ≤ Real.log 2 := by
      have : 0 ≤ δ₂ := by positivity
      linarith
    refine ⟨by change ga - 2 * r0 * D ≤ g uz; linarith, ?_⟩
    change ga - Real.log (P.rate q ua - P.rate p ua) - 2 * r0 * D - Real.log 2 ≤
      g uz - Real.log (P.rate q uz - P.rate p uz)
    linarith

/-- `r log((1+r)/r) ≤ 1` for positive `r`. -/
theorem mul_log_one_add_div_le_one {r : ℝ} (hr : 0 < r) : r * Real.log ((1 + r) / r) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 + r) / r by positivity)
  have h2 : (1 + r) / r - 1 = 1 / r := by field_simp; ring
  rw [h2] at h
  have := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_one_div_cancel hr.ne'] at this
  exact this

/-- At a target whose outer gap is at least one, the reciprocal slope is at
most a power of the outer logarithm. -/
theorem log_one_add_inv_slope_le (geometry : AngularGeometry P) (C0 : ℝ) (Pp : ℕ)
    (hC0 : geometry.constant ≤ C0) (hPp : geometry.polylogPower ≤ Pp)
    {p : Fin m} (hp : 0 < p.val) {u : ℝ} (hu : geometry.commonStart < u)
    (hg1 : 1 ≤ P.referenceLog ⟨p.val - 1, by omega⟩ u - P.referenceLog p u) :
    Real.log ((1 + (P.rate ⟨p.val - 1, by omega⟩ u - P.rate p u) / P.rate p u) /
      ((P.rate ⟨p.val - 1, by omega⟩ u - P.rate p u) / P.rate p u)) ≤
        Real.log (1 + C0 ^ 2) + (Pp + 1) * Real.log (P.referenceLog p u) := by
  set q : Fin m := ⟨p.val - 1, by omega⟩
  have hqp : q < p := by change p.val - 1 < p.val; omega
  have hC := geometry.constant_positive
  have hC0pos : 0 < C0 := hC.trans_le hC0
  have hstart : (geometry.room true q).start < u := by rw [geometry.common_start]; exact hu
  have hΛp := rate_pos_of_commonStart_lt geometry p hu
  have hspeed : 0 < P.rate q u - P.rate p u := by
    have := geometry.real_rate_order true q q p u hstart hqp; linarith
  have hf1 : 1 ≤ P.referenceLog p u := (geometry.reference_positive true q p u hstart).le
  have hlogle : 1 + Real.log (P.referenceLog p u) ≤ P.referenceLog p u := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < P.referenceLog p u)]
  have hlogf := Real.log_nonneg hf1
  have hpowle : (1 + Real.log (P.referenceLog p u)) ^ geometry.polylogPower ≤
      P.referenceLog p u ^ Pp :=
    (pow_le_pow_right₀ (by linarith) hPp).trans (pow_le_pow_left₀ (by linarith) hlogle _)
  have hΛle : P.rate p u ≤ C0 * P.referenceLog p u ^ (Pp + 1) := by
    have hrate := (geometry.real_rate_bounds true q p u hstart).2
    calc P.rate p u ≤ geometry.constant * P.referenceLog p u *
        (1 + Real.log (P.referenceLog p u)) ^ geometry.polylogPower := hrate
      _ ≤ C0 * P.referenceLog p u * P.referenceLog p u ^ Pp :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC0 (by linarith)) hpowle
            (pow_nonneg (by linarith) _) (by positivity)
      _ = C0 * P.referenceLog p u ^ (Pp + 1) := by ring
  have hlow := (geometry.real_gap_bounds true q q p u hstart hqp).1
  have hspeed1 : 1 / C0 ≤ P.rate q u - P.rate p u := by
    calc 1 / C0 ≤ 1 / geometry.constant := one_div_le_one_div_of_le hC hC0
      _ ≤ (P.referenceLog q u - P.referenceLog p u) / geometry.constant :=
          div_le_div_of_nonneg_right hg1 hC.le
      _ ≤ _ := hlow
  set r := (P.rate q u - P.rate p u) / P.rate p u with hr
  have hrpos : 0 < r := div_pos hspeed hΛp
  have hinv : 1 / r ≤ C0 ^ 2 * P.referenceLog p u ^ (Pp + 1) := by
    rw [hr, one_div_div, div_le_iff₀ hspeed]
    have h1 : C0 ^ 2 * P.referenceLog p u ^ (Pp + 1) * (1 / C0) = C0 * P.referenceLog p u ^ (Pp + 1) := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left hspeed1 (by positivity : (0:ℝ) ≤ C0 ^ 2 * P.referenceLog p u ^ (Pp + 1))
    linarith
  have heq : (1 + r) / r = 1 + 1 / r := by field_simp; ring
  rw [heq]
  have hfpow1 : 1 ≤ P.referenceLog p u ^ (Pp + 1) := one_le_pow₀ hf1
  calc Real.log (1 + 1 / r) ≤ Real.log ((1 + C0 ^ 2) * P.referenceLog p u ^ (Pp + 1)) := by
        apply Real.log_le_log (by positivity)
        nlinarith
    _ = Real.log (1 + C0 ^ 2) + (Pp + 1) * Real.log (P.referenceLog p u) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring

/-- One constant controls `x |1 + log x|^a` by `e^{x/2}` for every exponent up
to a fixed bound. -/
theorem exists_mul_polylog_le_exp_half_uniform (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a : ℕ, a ≤ N → ∀ x : ℝ, 0 < x →
      x * |1 + Real.log x| ^ a ≤ K * Real.exp (x / 2) := by
  obtain ⟨K, hK1, hK⟩ := exists_mul_polylog_le_exp_half N
  refine ⟨K + 2, by linarith, ?_⟩
  intro a ha x hx
  have hpow : |1 + Real.log x| ^ a ≤ 1 + |1 + Real.log x| ^ N := by
    rcases le_or_gt (|1 + Real.log x|) 1 with h | h
    · have := pow_le_one₀ (abs_nonneg _) h (n := a)
      have := pow_nonneg (abs_nonneg (1 + Real.log x)) N
      linarith
    · have := pow_le_pow_right₀ h.le ha
      linarith
  have hx2 : x ≤ 2 * Real.exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2); linarith
  calc x * |1 + Real.log x| ^ a ≤ x * (1 + |1 + Real.log x| ^ N) :=
        mul_le_mul_of_nonneg_left hpow hx.le
    _ = x + x * |1 + Real.log x| ^ N := by ring
    _ ≤ 2 * Real.exp (x / 2) + K * Real.exp (x / 2) := add_le_add hx2 (hK x hx)
    _ = (K + 2) * Real.exp (x / 2) := by ring

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The outer gap at a target with bounded slope is at most a fixed multiple
of a power of the outer logarithm, so its logarithm is a fixed multiple of
`1 + log f_p`. -/
theorem one_add_log_gap_le {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (geometry : AngularGeometry P) (C0 high : ℝ) (Pp : ℕ)
    (hC0 : geometry.constant ≤ C0) (hPp : geometry.polylogPower ≤ Pp) (hhigh : 0 < high)
    {p : Fin m} (hp : 0 < p.val) {u : ℝ} (hu : geometry.commonStart < u)
    (hslope : (P.rate ⟨p.val - 1, by omega⟩ u - P.rate p u) / P.rate p u ≤ high)
    (hg1 : 1 ≤ P.referenceLog ⟨p.val - 1, by omega⟩ u - P.referenceLog p u) :
    1 + Real.log (P.referenceLog ⟨p.val - 1, by omega⟩ u - P.referenceLog p u) ≤
      (2 + |Real.log (C0 ^ 2 * high)| + Pp) * (1 + Real.log (P.referenceLog p u)) := by
  set q : Fin m := ⟨p.val - 1, by omega⟩
  have hqp : q < p := by change p.val - 1 < p.val; omega
  have hC := geometry.constant_positive
  have hstart : (geometry.room true q).start < u := by rw [geometry.common_start]; exact hu
  have hΛp := rate_pos_of_commonStart_lt geometry p hu
  have hf1 : 1 ≤ P.referenceLog p u := (geometry.reference_positive true q p u hstart).le
  have hlogf := Real.log_nonneg hf1
  have hlogle : 1 + Real.log (P.referenceLog p u) ≤ P.referenceLog p u := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < P.referenceLog p u)]
  have hlow := (geometry.real_gap_bounds true q q p u hstart hqp).1
  have hrate := (geometry.real_rate_bounds true q p u hstart).2
  have hC0pos : 0 < C0 := hC.trans_le hC0
  have hspeed : P.rate q u - P.rate p u ≤ high * P.rate p u := by
    rw [div_le_iff₀ hΛp] at hslope; linarith
  have hpowle : (1 + Real.log (P.referenceLog p u)) ^ geometry.polylogPower ≤
      P.referenceLog p u ^ Pp := by
    calc (1 + Real.log (P.referenceLog p u)) ^ geometry.polylogPower ≤
        (1 + Real.log (P.referenceLog p u)) ^ Pp := pow_le_pow_right₀ (by linarith) hPp
      _ ≤ P.referenceLog p u ^ Pp := pow_le_pow_left₀ (by linarith) hlogle _
  have hΛle : P.rate p u ≤ C0 * P.referenceLog p u ^ (Pp + 1) := by
    calc P.rate p u ≤ geometry.constant * P.referenceLog p u *
        (1 + Real.log (P.referenceLog p u)) ^ geometry.polylogPower := hrate
      _ ≤ C0 * P.referenceLog p u * P.referenceLog p u ^ Pp :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC0 (by linarith)) hpowle
            (pow_nonneg (by linarith) _) (by positivity)
      _ = C0 * P.referenceLog p u ^ (Pp + 1) := by ring
  set g := P.referenceLog q u - P.referenceLog p u with hg
  have hgle : g ≤ C0 ^ 2 * high * P.referenceLog p u ^ (Pp + 1) := by
    have h1 : g ≤ geometry.constant * (P.rate q u - P.rate p u) := by
      rw [div_le_iff₀ hC] at hlow; linarith
    calc g ≤ geometry.constant * (P.rate q u - P.rate p u) := h1
      _ ≤ C0 * (high * (C0 * P.referenceLog p u ^ (Pp + 1))) := by
          apply mul_le_mul hC0 ((hspeed).trans (mul_le_mul_of_nonneg_left hΛle hhigh.le))
            (by linarith [geometry.real_rate_order true q q p u hstart hqp]) hC0pos.le
      _ = C0 ^ 2 * high * P.referenceLog p u ^ (Pp + 1) := by ring
  have hlog : Real.log g ≤ Real.log (C0 ^ 2 * high) + (Pp + 1) * Real.log (P.referenceLog p u) := by
    have := Real.log_le_log (by linarith) hgle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    push_cast at this
    linarith
  have habs := le_abs_self (Real.log (C0 ^ 2 * high))
  have hPp0 : (0 : ℝ) ≤ Pp := Nat.cast_nonneg _
  nlinarith [abs_nonneg (Real.log (C0 ^ 2 * high))]


end Hilbert16.PackageProofs.SourceRatios
