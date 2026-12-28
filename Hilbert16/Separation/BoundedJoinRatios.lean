import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GapDynamics
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.JoinRatios
import Hilbert16.Separation.SourceEscape
import Hilbert16.Separation.SourceWindows
import Hilbert16.Separation.TargetComparisons
/-!
Selected-join sources in the bounded-slope regimes. A target with bounded
slope confines a backward source to a window on which the outer gap speed and
outer rate vary by bounded factors, so `e^g/g'` keeps a fixed fraction of its
target value; forward it increases. Source: §3, lines 574–630.
-/

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

section Path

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

end Path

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

set_option maxHeartbeats 4000000 in
/-- Bounded central-slope ratio for selected-join sources.
Source: 03-separation.tex:542–543, 574–630. -/
theorem exists_bounded_central_slope_ratio_join_of_window (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) :
    ∀ ρ low high : ℝ, 0 < ρ → 0 < low → low ≤ high →
      ∃ c : ℝ, 0 < c ∧ ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          low ≤ precedingSlope (A.test i).path p hp a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (t : Fin m) (ht : t < (G.packet i sourceSign).sourceBand q),
            ((G.packet i sourceSign).source q).mechanism = .join t ht →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ low high hρ hlow hlh
  have hhigh : 0 < high := hlow.trans_le hlh
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  have hjp := G.bounds.joinPrecision_positive
  set C0 := A.commonBound with hC0def
  set Pp := Q.polylogPower with hPpdef
  set W' : ℝ := |B.sideWeight| with hW'
  have hW'0 : 0 ≤ W' := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set εs : ℝ := ∑ j, Q.epsilon j with hεs
  have hεs0 : 0 ≤ εs := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  set εinv : ℝ := ∑ j, 1 / Q.epsilon j with hεinv
  have hεinv0 : 0 ≤ εinv := Finset.sum_nonneg fun j _ => (one_div_pos.mpr (Q.epsilon_positive j)).le
  obtain ⟨farc, _, compc, hcompc, hcentral⟩ := exists_proxy_central_comparisons B
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  obtain ⟨K', hK'1, hK'⟩ := exists_mul_polylog_le_exp_half_uniform Pp
  set κ2 : ℝ := Real.exp (-(2 * high * D)) / 2 with hκ2
  have hκ2pos : 0 < κ2 := by positivity
  set c3 : ℝ := 1 / (εs + 1 + C0 * K') with hc3
  have hc3pos : 0 < c3 := by positivity
  set Kt : ℝ := Real.exp 1 * (2 + 2 * C0) with hKt
  have hKtpos : 0 < Kt := by positivity
  set c : ℝ := G.sourcePrecision * κ2 * c3 / (2 * Kt) with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨Dm, hDm, hunit⟩ := exists_join_adjacent_scale_unit G
  set K3 : ℝ := 2 + |Real.log (C0 ^ 2 * high)| + Pp with hK3
  have hK31 : 1 ≤ K3 := by
    have := abs_nonneg (Real.log (C0 ^ 2 * high))
    have : (0:ℝ) ≤ (Pp : ℝ) := Nat.cast_nonneg _
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨Tw, hTw1, hTw⟩ := exists_polylog_le_self
    (4 * C0 ^ 3 * D * K3 ^ Pp / Real.log 2 + 1) Pp (by positivity)
  obtain ⟨Tb, hTb1, hTb⟩ := exists_polylog_le_self (C0 ^ 3) Pp (by positivity)
  obtain ⟨T₂, hT₂1, hT₂⟩ := exists_exp_half_le_scaled_exp_div_of_polylog C0 1 Pp hC0 one_pos
  obtain ⟨T₄, hT₄1, hT₄⟩ := exists_exp_div_pow_ge_affine G.bounds.joinPrecision 1 (2 * Dm)
    |Real.log G.bounds.constant| 0 hjp one_pos
  obtain ⟨Ti, hTi1, hTi⟩ := exists_rate_polylog_le_exp
    (2 * (2 + W' * (m : ℝ)) * (C0 * εinv + 1) / Kt + 1) Pp (by positivity)
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)))
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, hfloorBase, hfloor⟩ :=
    exists_coupled_threshold_real_floor (combineCoupledFarThreshold far farc) (max Ue Ub + 1)
  set fLevel : ℝ := max (max 6 (C0 * D + 1)) (max (2 * T₄) (max T₂ (max Tw Ti))) with hfLevel
  set gLevel : ℝ := (C0 + 1 + Tb) * Real.exp (C0 * D) with hgLevel
  have hgLevel0 : 0 ≤ gLevel := by positivity
  set level : ℝ := 2 * D + fLevel + gLevel with hlevel
  have hf6 : 6 ≤ fLevel := (le_max_left _ _).trans (le_max_left _ _)
  let H := enlargeCoupledFarThreshold floor level
  refine ⟨c, hcpos, H, fun i u h => (combineCoupledFarThreshold_ready
    (hfloorBase i u (raiseComparisonThreshold_ready_base h))).1, ?_⟩
  intro i hp a ha hready _ hslope sourceSign q z hz hnz hx t ht hmech
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrBase := combineCoupledFarThreshold_ready (hfloorBase i _ hrFloor)
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  have hPg := Q.polylog_bound i
  have horder2 := Q.second_order i
  -- the target
  have hadom : a ∈ B.domain i := ha.1
  obtain ⟨asign, hasign⟩ := hadom
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset asign hasign)
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max Ue Ub + 1 < a.re := hfloor i a.re hastart.le hrFloor
  have hxa := (hcentral i a ha hrBase.2).1
  have hfpa : level ≤ (A.test i).path.referenceLog p a.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hgapa : ∀ (j l : Fin m), j < l →
      level ≤ (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog l a.re := by
    intro j l hjl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j l hjl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  have hlevel_pos : 0 < level := by linarith
  have hposa : ∀ (j : Fin m) (hj : j.val + 1 < m),
      0 < (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ a.re :=
    fun j hj => hlevel_pos.trans_le (hgapa j ⟨j.val + 1, hj⟩ (by change j.val < j.val + 1; omega))
  -- the source point and the drop of the outer logarithm
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤ D := by
    have h0 : ρ * ((A.test i).path.scale p a.re / compc) ≤
        B.comparison * (A.test i).path.scale p z.re := by
      have := mul_le_mul_of_nonneg_left hxa hρ.le
      linarith
    have h1 : ρ * (A.test i).path.scale p a.re ≤
        compc * (B.comparison * (A.test i).path.scale p z.re) := by
      have := mul_le_mul_of_nonneg_left h0 hcompc.le
      calc ρ * (A.test i).path.scale p a.re =
          compc * (ρ * ((A.test i).path.scale p a.re / compc)) := by field_simp
        _ ≤ _ := this
    have h2 : Real.exp ((A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re) ≤
        compc * B.comparison / ρ := by
      rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) hρ]
      simp only [FreePath.scale] at h1
      linarith
    exact ((Real.le_log_iff_exp_le (by positivity)).mpr h2).trans (le_max_right _ _)
  set fpa := (A.test i).path.referenceLog p a.re with hfpadef
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  have hfpz : D + fLevel ≤ fp := by linarith
  have hfpa2 : fpa ≤ 2 * fp := by linarith
  have hwindowfp : (A.test i).geometry.constant * D + 1 ≤ fp := by
    have h1 := (le_max_right (6:ℝ) (C0 * D + 1)).trans (le_max_left _ _ : max (6:ℝ) (C0 * D + 1) ≤ fLevel)
    have h3 : (A.test i).geometry.constant * D ≤ C0 * D := mul_le_mul_of_nonneg_right hgconst hD0
    linarith
  obtain ⟨hzwin, hposz, hgz⟩ := source_window (A.test i).geometry hp hD0 hacommon hzcommon
    hposa hdrop hwindowfp
  -- errors at the source
  have hzu : max Ue Ub ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ 1 / 2 :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans (hUe z.re ((le_max_left _ _).trans hzu)).le)
  have herrBz : B.error.value z.re ≤ 1 := (hUb z.re ((le_max_right _ _).trans hzu)).le
  have hstrictz : ∀ {a b : Fin m}, a < b →
      (A.test i).path.referenceLog b z.re < (A.test i).path.referenceLog a z.re :=
    fun hab => referenceLog_lt_of_adjacent (A.test i).path z.re
      (fun j hj => by linarith [hposz j hj]) hab
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by linarith [hposz j hj])
  -- indices
  set qq := previousLevel p hp with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  have htp : t < p := lt_of_lt_of_le ht ((G.packet i sourceSign).sourceBand_le q)
  have htq : t ≤ qq := by change t.val ≤ p.val - 1; have : t.val < p.val := htp; omega
  have hcollar : z ∈ ((A.test i).geometry.room sourceSign t).collar := by
    have hsupp := ((G.packet i sourceSign).source q).support hnz
    rw [hmech] at hsupp
    exact hsupp
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  set g0' := precedingGapSpeed (A.test i).path p hp a.re with hg0'
  have hg0level : level ≤ g0 := hgapa qq p hqqp
  have hstarta : ((A.test i).geometry.room sourceSign qq).start < a.re := by
    rw [(A.test i).geometry.common_start]; exact hacommon
  have hg0'pos : 0 < g0' := by
    have := (A.test i).geometry.real_rate_order sourceSign qq qq p a.re hstarta hqqp
    change 0 < (A.test i).path.rate qq a.re - (A.test i).path.rate p a.re
    linarith
  -- the window comparison of `g - log g'`
  have hg01 : 1 ≤ g0 := by
    have : 1 ≤ gLevel := by
      have h1 : 1 ≤ Real.exp (C0 * D) := Real.one_le_exp (by positivity)
      have h2 : 1 ≤ C0 + 1 + Tb := by linarith
      exact one_le_mul_of_one_le_of_one_le h2 h1
    linarith
  have hexpCD : Real.exp ((A.test i).geometry.constant * D) ≤ Real.exp (C0 * D) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hgconst hD0)
  have hg0big : (C0 + 1 + Tb) * Real.exp (C0 * D) ≤ g0 := by linarith
  have hgzlow : C0 + 1 + Tb ≤ g0 * Real.exp (-((A.test i).geometry.constant * D)) := by
    have h1 : (C0 + 1 + Tb) * Real.exp (C0 * D) * Real.exp (-(C0 * D)) ≤
        g0 * Real.exp (-(C0 * D)) := mul_le_mul_of_nonneg_right hg0big (Real.exp_pos _).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
    have h2 : Real.exp (-(C0 * D)) ≤ Real.exp (-((A.test i).geometry.constant * D)) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hgconst hD0])
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ g0)
    linarith
  have hlogf := Real.log_nonneg (by linarith : (1:ℝ) ≤ fpa)
  have hgaplog : 1 + Real.log g0 ≤ K3 * (1 + Real.log fpa) :=
    one_add_log_gap_le (A.test i).geometry C0 high Pp hgconst hPg hhigh hp hacommon hslope hg01
  have hδ : (A.test i).geometry.constant ^ 2 *
        (1 + Real.log g0) ^ (A.test i).geometry.polylogPower *
          ((A.test i).geometry.constant * D / fp) +
      (A.test i).geometry.constant ^ 2 * (1 + Real.log fpa) ^ (A.test i).geometry.polylogPower *
        ((A.test i).geometry.constant * D / fp) ≤ Real.log 2 := by
    have hfp0 : 0 < fp := by linarith
    have hlogg0 := Real.log_nonneg hg01
    have hbase : 1 ≤ K3 * (1 + Real.log fpa) := one_le_mul_of_one_le_of_one_le hK31 (by linarith)
    have hpow1 : (1 + Real.log g0) ^ (A.test i).geometry.polylogPower ≤
        (K3 * (1 + Real.log fpa)) ^ Pp :=
      (pow_le_pow_left₀ (by linarith) hgaplog _).trans (pow_le_pow_right₀ hbase hPg)
    have hpow2 : (1 + Real.log fpa) ^ (A.test i).geometry.polylogPower ≤
        (K3 * (1 + Real.log fpa)) ^ Pp :=
      (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hK31) _).trans
        (pow_le_pow_right₀ hbase hPg)
    have hC2 : (A.test i).geometry.constant ^ 2 ≤ C0 ^ 2 := pow_le_pow_left₀ hgC.le hgconst 2
    have hCD : (A.test i).geometry.constant * D / fp ≤ 2 * C0 * D / fpa := by
      rw [div_le_div_iff₀ hfp0 (by linarith)]
      have h1 := mul_le_mul_of_nonneg_right hgconst hD0
      have h2 := mul_le_mul h1 hfpa2 (by linarith) (by positivity)
      linarith
    have hCD0 : 0 ≤ (A.test i).geometry.constant * D / fp := by positivity
    have hterm : ∀ y : ℝ, 0 ≤ y → y ≤ (K3 * (1 + Real.log fpa)) ^ Pp →
        (A.test i).geometry.constant ^ 2 * y * ((A.test i).geometry.constant * D / fp) ≤
          C0 ^ 2 * (K3 * (1 + Real.log fpa)) ^ Pp * (2 * C0 * D / fpa) := by
      intro y hy0 hy
      apply mul_le_mul (mul_le_mul hC2 hy hy0 (by positivity)) hCD hCD0 (by positivity)
    have h1 := hterm _ (by positivity) hpow1
    have h2 := hterm _ (by positivity) hpow2
    have htw := hTw fpa (by
      have h1 : Tw ≤ fLevel := (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
      linarith)
    have hfpa0 : 0 < fpa := by linarith
    have hkey : 2 * (C0 ^ 2 * (K3 * (1 + Real.log fpa)) ^ Pp * (2 * C0 * D / fpa)) ≤ Real.log 2 := by
      rw [mul_pow]
      have heq : 2 * (C0 ^ 2 * (K3 ^ Pp * (1 + Real.log fpa) ^ Pp) * (2 * C0 * D / fpa)) =
          Real.log 2 * ((4 * C0 ^ 3 * D * K3 ^ Pp / Real.log 2) * (1 + Real.log fpa) ^ Pp) / fpa := by
        field_simp; ring
      rw [heq, div_le_iff₀ hfpa0]
      have hpow0 : 0 ≤ (1 + Real.log fpa) ^ Pp := by positivity
      have hX : (4 * C0 ^ 3 * D * K3 ^ Pp / Real.log 2) * (1 + Real.log fpa) ^ Pp ≤ fpa := by
        linarith
      have := mul_le_mul_of_nonneg_left hX hlog2.le
      linarith
    linarith
  have hbig : ∀ x : ℝ, g0 ≤ x → (A.test i).geometry.constant ^ 3 *
      (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤ x := by
    intro x hx
    have hx1 : 1 ≤ x := hg01.trans hx
    have hTbg : Tb ≤ gLevel := le_trans (by linarith : Tb ≤ C0 + 1 + Tb)
      (le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity)))
    have hxT : Tb ≤ x := by linarith
    have hlogx := Real.log_nonneg hx1
    calc (A.test i).geometry.constant ^ 3 * (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤
        C0 ^ 3 * (1 + Real.log x) ^ Pp :=
          mul_le_mul (pow_le_pow_left₀ hgC.le hgconst 3) (pow_le_pow_right₀ (by linarith) hPg)
            (by positivity) (by positivity)
      _ ≤ x := hTb x hxT
  have hwin := gap_sub_log_speed_window (A.test i).geometry hp horder2 hD0 hacommon hzcommon hposa
    hdrop hwindowfp (le_trans (show (1:ℝ) ≤ C0 + 1 + Tb by linarith) hgzlow) hδ hbig
  change g0 - Real.log g0' - 2 * (g0' / (A.test i).path.rate p a.re) * D - Real.log 2 ≤
    ((A.test i).path.referenceLog qq z.re - fp) -
      Real.log ((A.test i).path.rate qq z.re - (A.test i).path.rate p z.re) at hwin
  have hslope' : g0' / (A.test i).path.rate p a.re ≤ high := hslope
  set gz := (A.test i).path.referenceLog qq z.re - fp with hgz'
  set gz' := (A.test i).path.rate qq z.re - (A.test i).path.rate p z.re with hgz''
  have hroomz : ∀ s j, ((A.test i).geometry.room s j).start < z.re := by
    intro s j; rw [(A.test i).geometry.common_start]; exact hzcommon
  have hgz'pos : 0 < gz' := by
    have := (A.test i).geometry.real_rate_order sourceSign qq qq p z.re (hroomz sourceSign qq) hqqp
    linarith
  have hratio : Real.log κ2 + (g0 - Real.log g0') ≤ gz - Real.log gz' := by
    have h1 : 2 * (g0' / (A.test i).path.rate p a.re) * D ≤ 2 * high * D :=
      mul_le_mul_of_nonneg_right (by linarith) hD0
    have h2 : Real.log κ2 = -(2 * high * D) - Real.log 2 := by
      rw [hκ2, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    linarith
  -- the source gap is large
  have hgzbig : C0 + 1 ≤ gz := by
    have hgz2 : g0 * Real.exp (-((A.test i).geometry.constant * D)) ≤ gz := hgz
    have h1 : C0 + 1 + Tb ≤ gz := hgzlow.trans hgz2
    linarith
  have hgz'1 : 1 ≤ gz' := by
    have hlowz := ((A.test i).geometry.real_gap_bounds sourceSign qq qq p z.re (hroomz sourceSign qq)
      hqqp).1
    have : gz / (A.test i).geometry.constant ≤ gz' := hlowz
    have h2 : 1 ≤ gz / (A.test i).geometry.constant := by
      rw [le_div_iff₀ hgC]; linarith
    linarith
  -- the join gap
  set ft := (A.test i).path.referenceLog t z.re with hftdef
  set fq := (A.test i).path.referenceLog qq z.re with hfqdef
  set Δ := ft - fq with hΔ
  have hΔ0 : 0 ≤ Δ := by have := horderz htq; linarith
  have hspeedt := join_speed_le_preceding (A.test i).geometry htq
    (hK' (A.test i).geometry.polylogPower hPg) hzcommon (fun h => by
      have := hstrictz h; linarith)
  set J := ft - fp with hJ
  have hJeq : J = gz + Δ := by rw [hJ, hgz', hΔ]; ring
  have hJ' : (A.test i).path.rate t z.re - (A.test i).path.rate p z.re =
      ((A.test i).path.rate t z.re - (A.test i).path.rate qq z.re) + gz' := by rw [hgz'']; ring
  have hεt : (A.test i).geometry.epsilon t ≤ εs := by
    rw [Q.epsilon_fixed i t]
    exact Finset.single_le_sum (fun j _ => (Q.epsilon_positive j).le) (Finset.mem_univ t)
  have hεt0 := (A.test i).geometry.epsilon_positive t
  have hexpΔ : 1 ≤ Real.exp (Δ / 2) := Real.one_le_exp (by linarith)
  have hden : (A.test i).geometry.epsilon t +
      ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) ≤
        (εs + 1 + C0 * K') * gz' * Real.exp (Δ / 2) := by
    rw [hJ']
    have h1 : (A.test i).geometry.constant * K' * Real.exp (Δ / 2) ≤ C0 * K' * Real.exp (Δ / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgconst (by linarith)) (by positivity)
    have hGE : 1 ≤ gz' * Real.exp (Δ / 2) := one_le_mul_of_one_le_of_one_le hgz'1 hexpΔ
    have h2 : εs ≤ εs * (gz' * Real.exp (Δ / 2)) := le_mul_of_one_le_right hεs0 hGE
    have h3 : gz' ≤ gz' * Real.exp (Δ / 2) := le_mul_of_one_le_right (by linarith) hexpΔ
    have h4 : C0 * K' * Real.exp (Δ / 2) ≤ C0 * K' * Real.exp (Δ / 2) * gz' :=
      le_mul_of_one_le_right (by positivity) hgz'1
    have hεle := hεt
    linarith
  -- `e^J/(ε + J')` against the target `e^{g0}/g0'`
  have hdenpos : 0 < (A.test i).geometry.epsilon t +
      ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) := by
    have := (A.test i).geometry.real_rate_order sourceSign t t p z.re (hroomz sourceSign t) htp
    linarith
  have hmain : κ2 * c3 * (Real.exp g0 / g0') ≤ Real.exp J / ((A.test i).geometry.epsilon t +
      ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) := by
    have hr := Real.exp_le_exp.mpr hratio
    rw [Real.exp_add, Real.exp_log hκ2pos, Real.exp_sub, Real.exp_log hg0'pos, Real.exp_sub,
      Real.exp_log hgz'pos] at hr
    rw [le_div_iff₀ hdenpos]
    have hJexp : Real.exp J = Real.exp gz * Real.exp Δ := by rw [hJeq, Real.exp_add]
    have hsplitΔ : Real.exp Δ = Real.exp (Δ / 2) * Real.exp (Δ / 2) := by
      rw [← Real.exp_add]; ring_nf
    calc κ2 * c3 * (Real.exp g0 / g0') * ((A.test i).geometry.epsilon t +
          ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
        κ2 * c3 * (Real.exp g0 / g0') * ((εs + 1 + C0 * K') * gz' * Real.exp (Δ / 2)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = (κ2 * (Real.exp g0 / g0')) * gz' * Real.exp (Δ / 2) := by
          rw [hc3]; field_simp
      _ ≤ (Real.exp gz / gz') * gz' * Real.exp (Δ / 2) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hgz'pos.le) (by positivity)
      _ = Real.exp gz * Real.exp (Δ / 2) := by field_simp
      _ ≤ Real.exp J := by
          rw [hJexp, hsplitΔ]
          have hEE : Real.exp (Δ / 2) ≤ Real.exp (Δ / 2) * Real.exp (Δ / 2) :=
            le_mul_of_one_le_right (Real.exp_pos _).le hexpΔ
          have := mul_le_mul_of_nonneg_left hEE (Real.exp_pos gz).le
          linarith
  -- scalar conditions
  have hfp6 : 6 ≤ fp := by linarith
  have hft_ge : fp ≤ ft := horderz htp.le
  have hpolyfix : ∀ x : ℝ, 1 ≤ x → (A.test i).geometry.constant * x *
      (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤ C0 * x * (1 + Real.log x) ^ Pp := by
    intro x hx
    have hlog := Real.log_nonneg hx
    exact mul_le_mul (mul_le_mul_of_nonneg_right hgconst (by linarith))
      (pow_le_pow_right₀ (by linarith) hPg) (pow_nonneg (by linarith) _)
      (mul_nonneg hC0.le (by linarith))
  have hΛt := ((A.test i).geometry.real_rate_bounds sourceSign t t z.re (hroomz sourceSign t)).2.trans
    (hpolyfix ft (by linarith))
  have hΛtpos := (A.test i).geometry.rates_positive sourceSign t z.re (hroomz sourceSign t)
  have hJt : Real.exp (ft / 2) ≤ (A.test i).path.joinCost t z.re := by
    have := hT₂ ft ((A.test i).path.rate t z.re) (by
      have : T₂ ≤ fLevel := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith) hΛtpos hΛt
    simpa [FreePath.joinCost, FreePath.scale] using this
  have hΔZ : ‖((A.test i).geometry.determination sourceSign
      ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt⟩).scale p z -
      ((A.test i).geometry.determination sourceSign t).scale p z‖ ≤ 1 := by
    apply hunit i sourceSign t htp z hcollar
      ((B.far).packet_ready i z.re (B.ready i z hzfull)) horderz (by linarith)
    have hT4 := hT₄ (fp / 2) (by
      have : 2 * T₄ ≤ fLevel := (le_max_left _ _).trans (le_max_right _ _)
      linarith)
    simp only [pow_zero, mul_one, div_one, one_mul] at hT4
    have hexp : Real.exp (fp / 2) ≤ (A.test i).path.joinCost t z.re :=
      (Real.exp_le_exp.mpr (by linarith)).trans hJt
    have := mul_le_mul_of_nonneg_left hexp hjp.le
    linarith
  set Φ := c * Real.exp g0 / g0' with hΦdef
  have hΦ0 : 0 ≤ Φ := by positivity
  have hΦbound : Φ ≤ (G.sourcePrecision / (2 * Kt)) * (Real.exp J /
      ((A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) := by
    have heq : Φ = (G.sourcePrecision / (2 * Kt)) * (κ2 * c3 * (Real.exp g0 / g0')) := by
      rw [hΦdef, hc]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hmain (by positivity)
  have hcond₁ : Φ * (Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) *
      ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) ≤
      G.sourcePrecision / 2 * Real.exp (ft - fp) := by
    have hK : Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) ≤ Kt :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
    calc Φ * (Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) *
        ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) ≤
        (G.sourcePrecision / (2 * Kt)) * (Real.exp J / ((A.test i).geometry.epsilon t +
          ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) *
          (Kt * ((A.test i).geometry.epsilon t +
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) := by
          apply mul_le_mul hΦbound (mul_le_mul_of_nonneg_right hK hdenpos.le) (by positivity)
            (by positivity)
      _ = G.sourcePrecision / 2 * Real.exp (ft - fp) := by
          rw [hJ]; field_simp
  have hcond₂ : Φ * (2 + |B.sideWeight| * (m : ℝ)) ≤
      G.sourcePrecision / 2 * (A.test i).path.joinCost t z.re := by
    have hΛp := ((A.test i).geometry.real_rate_bounds sourceSign p p z.re (hroomz sourceSign p)).2.trans
      (hpolyfix fp (by linarith))
    have hεinvt : 1 / (A.test i).geometry.epsilon t ≤ εinv := by
      rw [Q.epsilon_fixed i t]
      exact Finset.single_le_sum (fun j _ => (one_div_pos.mpr (Q.epsilon_positive j)).le)
        (Finset.mem_univ t)
    -- `e^J/(ε + J') ≤ e^{-f_p}(Λ_p/ε + 1) J_t`
    have hΛp0 := (A.test i).geometry.rates_positive sourceSign p z.re (hroomz sourceSign p)
    have hJ'0 : 0 ≤ (A.test i).path.rate t z.re - (A.test i).path.rate p z.re := by
      have := (A.test i).geometry.real_rate_order sourceSign t t p z.re (hroomz sourceSign t) htp
      linarith
    have hratioJt : Real.exp J / ((A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
          Real.exp (-fp) * ((A.test i).path.rate p z.re * εinv + 1) *
            (A.test i).path.joinCost t z.re := by
      have hJt_eq : (A.test i).path.joinCost t z.re = Real.exp ft / (A.test i).path.rate t z.re := rfl
      rw [hJt_eq, div_le_iff₀ hdenpos]
      have hexpJ : Real.exp J = Real.exp (-fp) * Real.exp ft := by
        rw [← Real.exp_add, hJ]; ring_nf
      have hkey : (A.test i).path.rate t z.re ≤ ((A.test i).path.rate p z.re * εinv + 1) *
          ((A.test i).geometry.epsilon t +
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) := by
        have h1 : (A.test i).path.rate p z.re ≤ (A.test i).path.rate p z.re * εinv *
            (A.test i).geometry.epsilon t := by
          have := mul_le_mul_of_nonneg_left hεinvt hΛp0.le
          rw [mul_one_div, div_le_iff₀ hεt0] at this
          linarith
        have hn1 : 0 ≤ (A.test i).path.rate p z.re * εinv *
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) :=
          mul_nonneg (mul_nonneg hΛp0.le hεinv0) hJ'0
        linarith
      rw [hexpJ]
      have hpos1 : 0 < Real.exp (-fp) * Real.exp ft := by positivity
      calc Real.exp (-fp) * Real.exp ft = Real.exp (-fp) * Real.exp ft /
            (A.test i).path.rate t z.re * (A.test i).path.rate t z.re := by field_simp
        _ ≤ Real.exp (-fp) * Real.exp ft / (A.test i).path.rate t z.re *
            (((A.test i).path.rate p z.re * εinv + 1) * ((A.test i).geometry.epsilon t +
              ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = _ := by ring
    have hsmall : (2 + W' * (m : ℝ)) * ((A.test i).path.rate p z.re * εinv + 1) ≤
        Kt * Real.exp fp := by
      have hTi' := hTi fp (by
        have : Ti ≤ fLevel := (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
        linarith)
      have hlogfp := Real.log_nonneg (by linarith : (1:ℝ) ≤ fp)
      have hpoly1 : 1 ≤ fp * (1 + Real.log fp) ^ Pp :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
      have h1 : (A.test i).path.rate p z.re * εinv + 1 ≤ (C0 * εinv + 1) * (fp * (1 + Real.log fp) ^ Pp) := by
        have := mul_le_mul_of_nonneg_right hΛp hεinv0
        linarith
      have h2 : (2 + W' * (m : ℝ)) * ((C0 * εinv + 1) * (fp * (1 + Real.log fp) ^ Pp)) ≤
          Kt * Real.exp fp := by
        have heq : (2 + W' * (m : ℝ)) * ((C0 * εinv + 1) * (fp * (1 + Real.log fp) ^ Pp)) =
            Kt / 2 * ((2 * (2 + W' * (m : ℝ)) * (C0 * εinv + 1) / Kt) * fp * (1 + Real.log fp) ^ Pp) := by
          field_simp
        rw [heq]
        have h3 : (2 * (2 + W' * (m : ℝ)) * (C0 * εinv + 1) / Kt) * fp * (1 + Real.log fp) ^ Pp ≤
            Real.exp fp := by
          have hpos : 0 ≤ fp * (1 + Real.log fp) ^ Pp := by positivity
          linarith
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ Kt / 2)
        have hKe : 0 ≤ Kt * Real.exp fp := by positivity
        linarith
      have h0 : 0 ≤ 2 + W' * (m : ℝ) := by positivity
      exact (mul_le_mul_of_nonneg_left h1 h0).trans h2
    have hJt0 : 0 ≤ (A.test i).path.joinCost t z.re := (Real.exp_pos _).le.trans hJt
    calc Φ * (2 + |B.sideWeight| * (m : ℝ)) ≤
        (G.sourcePrecision / (2 * Kt)) * (Real.exp (-fp) * ((A.test i).path.rate p z.re * εinv + 1) *
          (A.test i).path.joinCost t z.re) * (2 + W' * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (hΦbound.trans (mul_le_mul_of_nonneg_left hratioJt
            (by positivity))) (by positivity)
      _ = G.sourcePrecision / (2 * Kt) * Real.exp (-fp) *
          ((2 + W' * (m : ℝ)) * ((A.test i).path.rate p z.re * εinv + 1)) *
            (A.test i).path.joinCost t z.re := by ring
      _ ≤ G.sourcePrecision / (2 * Kt) * Real.exp (-fp) * (Kt * Real.exp fp) *
            (A.test i).path.joinCost t z.re := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity)) hJt0
      _ = G.sourcePrecision / 2 * (A.test i).path.joinCost t z.re := by
          rw [Real.exp_neg]; field_simp
  exact join_source_ratio_core B ht hmech hz hnz herrz herrBz hfp6 htp hΔZ hΦ0 hcond₁ hcond₂

set_option maxHeartbeats 4000000 in
/-- Bounded-slope ratio for selected-join sources at preceding-fringe targets.
Source: 03-separation.tex:535–541, 574–630. -/
theorem exists_bounded_slope_ratio_join_of_window (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) :
    ∀ ρ high : ℝ, 0 < ρ → 0 < high →
      ∃ c : ℝ, 0 < c ∧ ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (t : Fin m) (ht : t < (G.packet i sourceSign).sourceBand q),
            ((G.packet i sourceSign).source q).mechanism = .join t ht →
            c * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ high hρ hhigh
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  have hjp := G.bounds.joinPrecision_positive
  set C0 := A.commonBound with hC0def
  set Pp := Q.polylogPower with hPpdef
  set W' : ℝ := |B.sideWeight| with hW'
  have hW'0 : 0 ≤ W' := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set εs : ℝ := ∑ j, Q.epsilon j with hεs
  have hεs0 : 0 ≤ εs := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  set εinv : ℝ := ∑ j, 1 / Q.epsilon j with hεinv
  have hεinv0 : 0 ≤ εinv := Finset.sum_nonneg fun j _ => (one_div_pos.mpr (Q.epsilon_positive j)).le
  obtain ⟨farc, _, compc, hcompc, hfringe⟩ := exists_proxy_fringe_comparisons Q B
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  obtain ⟨K', hK'1, hK'⟩ := exists_mul_polylog_le_exp_half_uniform Pp
  set κ2 : ℝ := Real.exp (-(2 * (high * D + 1))) / 2 with hκ2
  have hκ2pos : 0 < κ2 := by positivity
  set c3 : ℝ := 1 / (εs + 1 + C0 * K') with hc3
  have hc3pos : 0 < c3 := by positivity
  set Kt : ℝ := Real.exp 1 * (2 + 2 * C0) with hKt
  have hKtpos : 0 < Kt := by positivity
  set c : ℝ := G.sourcePrecision * κ2 * c3 / (2 * Kt) with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨Dm, hDm, hunit⟩ := exists_join_adjacent_scale_unit G
  set K3 : ℝ := 2 + |Real.log (C0 ^ 2 * high)| + Pp with hK3
  have hK31 : 1 ≤ K3 := by
    have := abs_nonneg (Real.log (C0 ^ 2 * high))
    have : (0:ℝ) ≤ (Pp : ℝ) := Nat.cast_nonneg _
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K4 : ℝ := D + Real.log (1 + C0 ^ 2) + Pp + 1 with hK4
  have hlogC : 0 ≤ Real.log (1 + C0 ^ 2) := Real.log_nonneg (by nlinarith)
  have hK41 : 1 ≤ K4 := by
    have : (0:ℝ) ≤ (Pp : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨Tw, hTw1, hTw⟩ := exists_polylog_le_self
    (4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2 + 2 * (C0 + 2) * K4 + 1) (Pp + 1) (by positivity)
  obtain ⟨Tb, hTb1, hTb⟩ := exists_polylog_le_self (C0 ^ 3) Pp (by positivity)
  obtain ⟨T₂, hT₂1, hT₂⟩ := exists_exp_half_le_scaled_exp_div_of_polylog C0 1 Pp hC0 one_pos
  obtain ⟨T₄, hT₄1, hT₄⟩ := exists_exp_div_pow_ge_affine G.bounds.joinPrecision 1 (2 * Dm)
    |Real.log G.bounds.constant| 0 hjp one_pos
  obtain ⟨Ti, hTi1, hTi⟩ := exists_rate_polylog_le_exp
    (2 * (2 + W' * (m : ℝ)) * (C0 * εinv + 1) / Kt + 1) Pp (by positivity)
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)))
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, hfloorBase, hfloor⟩ :=
    exists_coupled_threshold_real_floor (combineCoupledFarThreshold far farc) (max Ue Ub + 1)
  set fLevel : ℝ := max (max 6 (C0 * D + 1)) (max (2 * T₄) (max T₂ (max Tw Ti))) with hfLevel
  set gLevel : ℝ := C0 + 1 + Tb + 2 + 2 * (high * D + 1) with hgLevel
  have hgLevel0 : 0 ≤ gLevel := by positivity
  set level : ℝ := 2 * fLevel + gLevel + Tw with hlevel
  have hf6 : 6 ≤ fLevel := (le_max_left _ _).trans (le_max_left _ _)
  let H := enlargeCoupledFarThreshold floor level
  refine ⟨c, hcpos, H, fun i u h => (combineCoupledFarThreshold_ready
    (hfloorBase i u (raiseComparisonThreshold_ready_base h))).1, ?_⟩
  intro i sign hp a ha hready hslope sourceSign q z hz hnz hx t ht hmech
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrBase := combineCoupledFarThreshold_ready (hfloorBase i _ hrFloor)
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  have hPg := Q.polylog_bound i
  have horder2 := Q.second_order i
  -- the target
  have hasign := ha.1
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset sign hasign)
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max Ue Ub + 1 < a.re := hfloor i a.re hastart.le hrFloor
  have hxa := (hfringe compc le_rfl i sign hp a ha hrBase.2).1
  have hfpa : level ≤ (A.test i).path.referenceLog p a.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hgapa : ∀ (j l : Fin m), j < l →
      level ≤ (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog l a.re := by
    intro j l hjl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j l hjl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  have hlevel_pos : 0 < level := by linarith
  have hposa : ∀ (j : Fin m) (hj : j.val + 1 < m),
      0 < (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ a.re :=
    fun j hj => hlevel_pos.trans_le (hgapa j ⟨j.val + 1, hj⟩ (by change j.val < j.val + 1; omega))
  -- the source point
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  -- the target gap and slope
  set qq := previousLevel p hp with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  set g0' := precedingGapSpeed (A.test i).path p hp a.re with hg0'
  have hg0level : level ≤ g0 := hgapa qq p hqqp
  have hstarta : ((A.test i).geometry.room sign qq).start < a.re := by
    rw [(A.test i).geometry.common_start]; exact hacommon
  have hg0'pos : 0 < g0' := by
    have := (A.test i).geometry.real_rate_order sign qq qq p a.re hstarta hqqp
    change 0 < (A.test i).path.rate qq a.re - (A.test i).path.rate p a.re
    linarith
  have hΛpa : 0 < (A.test i).path.rate p a.re := rate_pos_of_commonStart_lt _ p hacommon
  set r0 := precedingSlope (A.test i).path p hp a.re with hr0
  have hr0eq : r0 = g0' / (A.test i).path.rate p a.re := rfl
  have hr0pos : 0 < r0 := by rw [hr0eq]; exact div_pos hg0'pos hΛpa
  have hg01 : 1 ≤ g0 := by
    have : 1 ≤ gLevel := by
      have : 0 ≤ 2 * (high * D + 1) := by positivity
      linarith
    linarith
  set Da := D + Real.log ((1 + r0) / r0) with hDa
  have hlogr0 : 0 ≤ Real.log ((1 + r0) / r0) :=
    Real.log_nonneg (by rw [le_div_iff₀ hr0pos]; linarith)
  have hDa0 : 0 ≤ Da := by linarith
  -- the drop of the outer logarithm
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤ Da := by
    have h0 : ρ * ((A.test i).path.scale p a.re * r0 / (1 + r0) / compc) ≤
        B.comparison * (A.test i).path.scale p z.re := by
      have := mul_le_mul_of_nonneg_left hxa hρ.le
      linarith
    simp only [FreePath.scale] at h0
    have h1 : Real.exp ((A.test i).path.referenceLog p a.re) * (ρ * r0) ≤
        compc * B.comparison * (1 + r0) * Real.exp ((A.test i).path.referenceLog p z.re) := by
      have := mul_le_mul_of_nonneg_left h0 (by positivity : (0:ℝ) ≤ compc * (1 + r0))
      have heq : compc * (1 + r0) * (ρ * (Real.exp ((A.test i).path.referenceLog p a.re) * r0 /
          (1 + r0) / compc)) = Real.exp ((A.test i).path.referenceLog p a.re) * (ρ * r0) := by
        field_simp
      linarith
    have h2 : Real.exp ((A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re) ≤
        compc * B.comparison * (1 + r0) / (ρ * r0) := by
      rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have h3 := (Real.le_log_iff_exp_le (by positivity)).mpr h2
    have heq : compc * B.comparison * (1 + r0) / (ρ * r0) =
        (compc * B.comparison / ρ) * ((1 + r0) / r0) := by field_simp
    rw [heq, Real.log_mul (by positivity) (by positivity)] at h3
    have := le_max_right 0 (Real.log (compc * B.comparison / ρ))
    linarith
  set fpa := (A.test i).path.referenceLog p a.re with hfpadef
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  -- the length of the window
  have hlogf := Real.log_nonneg (by linarith : (1:ℝ) ≤ fpa)
  have hlogslope : Real.log ((1 + r0) / r0) ≤ Real.log (1 + C0 ^ 2) + (Pp + 1) * Real.log fpa :=
    log_one_add_inv_slope_le (A.test i).geometry C0 Pp hgconst hPg hp hacommon hg01
  have hDaK : Da ≤ K4 * (1 + Real.log fpa) := by
    have h1 : ((Pp : ℝ) + 1) * Real.log fpa ≤ K4 * Real.log fpa :=
      mul_le_mul_of_nonneg_right (by linarith) hlogf
    linarith
  have htw := hTw fpa (by linarith)
  set Y := (1 + Real.log fpa) ^ (Pp + 1) with hY
  have hY1 : 1 + Real.log fpa ≤ Y := by
    rw [hY]
    exact le_self_pow₀ (by linarith) (by omega)
  have hYpos : 0 ≤ Y := by positivity
  have hfpa0 : 0 < fpa := by linarith
  have hDaY : (C0 + 2) * Da ≤ fpa / 2 := by
    have h1 : (C0 + 2) * Da ≤ (C0 + 2) * (K4 * Y) :=
      mul_le_mul_of_nonneg_left (hDaK.trans (mul_le_mul_of_nonneg_left hY1 (by linarith)))
        (by linarith)
    have h2 : 0 ≤ (4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2) * Y := by positivity
    nlinarith
  have hfpz : fpa / 2 ≤ fp := by nlinarith
  have hfpzL : fLevel ≤ fp := by linarith
  have hfpa2 : fpa ≤ 2 * fp := by linarith
  have hwindowfp : (A.test i).geometry.constant * Da + 1 ≤ fp := by
    have h3 : (A.test i).geometry.constant * Da ≤ C0 * Da := mul_le_mul_of_nonneg_right hgconst hDa0
    have h4 : 2 ≤ fpa := by linarith
    nlinarith
  obtain ⟨hzwin, hposz, _⟩ := source_window (A.test i).geometry hp hDa0 hacommon hzcommon
    hposa hdrop hwindowfp
  -- errors at the source
  have hzu : max Ue Ub ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ 1 / 2 :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans (hUe z.re ((le_max_left _ _).trans hzu)).le)
  have herrBz : B.error.value z.re ≤ 1 := (hUb z.re ((le_max_right _ _).trans hzu)).le
  have hstrictz : ∀ {a b : Fin m}, a < b →
      (A.test i).path.referenceLog b z.re < (A.test i).path.referenceLog a z.re :=
    fun hab => referenceLog_lt_of_adjacent (A.test i).path z.re
      (fun j hj => by linarith [hposz j hj]) hab
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by linarith [hposz j hj])
  -- the join index
  have htp : t < p := lt_of_lt_of_le ht ((G.packet i sourceSign).sourceBand_le q)
  have htq : t ≤ qq := by change t.val ≤ p.val - 1; have : t.val < p.val := htp; omega
  have hcollar : z ∈ ((A.test i).geometry.room sourceSign t).collar := by
    have hsupp := ((G.packet i sourceSign).source q).support hnz
    rw [hmech] at hsupp
    exact hsupp
  -- the window comparison of `g - log g'`
  have hr0Da : r0 * Da ≤ high * D + 1 := by
    have h1 : r0 * D ≤ high * D := mul_le_mul_of_nonneg_right hslope hD0
    have h2 := mul_log_one_add_div_le_one hr0pos
    have : r0 * Da = r0 * D + r0 * Real.log ((1 + r0) / r0) := by rw [hDa]; ring
    linarith
  have hgaplog : 1 + Real.log g0 ≤ K3 * (1 + Real.log fpa) :=
    one_add_log_gap_le (A.test i).geometry C0 high Pp hgconst hPg hhigh hp hacommon hslope hg01
  have hδ : (A.test i).geometry.constant ^ 2 *
        (1 + Real.log g0) ^ (A.test i).geometry.polylogPower *
          ((A.test i).geometry.constant * Da / fp) +
      (A.test i).geometry.constant ^ 2 * (1 + Real.log fpa) ^ (A.test i).geometry.polylogPower *
        ((A.test i).geometry.constant * Da / fp) ≤ Real.log 2 := by
    have hfp0 : 0 < fp := by linarith
    have hlogg0 := Real.log_nonneg hg01
    have hbase : 1 ≤ K3 * (1 + Real.log fpa) := one_le_mul_of_one_le_of_one_le hK31 (by linarith)
    have hpow1 : (1 + Real.log g0) ^ (A.test i).geometry.polylogPower ≤
        (K3 * (1 + Real.log fpa)) ^ Pp :=
      (pow_le_pow_left₀ (by linarith) hgaplog _).trans (pow_le_pow_right₀ hbase hPg)
    have hpow2 : (1 + Real.log fpa) ^ (A.test i).geometry.polylogPower ≤
        (K3 * (1 + Real.log fpa)) ^ Pp :=
      (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hK31) _).trans
        (pow_le_pow_right₀ hbase hPg)
    have hC2 : (A.test i).geometry.constant ^ 2 ≤ C0 ^ 2 := pow_le_pow_left₀ hgC.le hgconst 2
    have hCD : (A.test i).geometry.constant * Da / fp ≤ 2 * C0 * Da / fpa := by
      rw [div_le_div_iff₀ hfp0 hfpa0]
      have h1 := mul_le_mul_of_nonneg_right hgconst hDa0
      have h2 := mul_le_mul h1 hfpa2 (by linarith) (by positivity)
      linarith
    have hCD0 : 0 ≤ (A.test i).geometry.constant * Da / fp := by positivity
    have hterm : ∀ y : ℝ, 0 ≤ y → y ≤ (K3 * (1 + Real.log fpa)) ^ Pp →
        (A.test i).geometry.constant ^ 2 * y * ((A.test i).geometry.constant * Da / fp) ≤
          C0 ^ 2 * (K3 * (1 + Real.log fpa)) ^ Pp * (2 * C0 * Da / fpa) := by
      intro y hy0 hy
      apply mul_le_mul (mul_le_mul hC2 hy hy0 (by positivity)) hCD hCD0 (by positivity)
    have h1 := hterm _ (by positivity) hpow1
    have h2 := hterm _ (by positivity) hpow2
    have hkey : 2 * (C0 ^ 2 * (K3 * (1 + Real.log fpa)) ^ Pp * (2 * C0 * Da / fpa)) ≤ Real.log 2 := by
      rw [mul_pow]
      have hDaY' : Da * (1 + Real.log fpa) ^ Pp ≤ K4 * Y := by
        have h1 := mul_le_mul_of_nonneg_right hDaK (by positivity : (0:ℝ) ≤ (1 + Real.log fpa) ^ Pp)
        have h2 : K4 * (1 + Real.log fpa) * (1 + Real.log fpa) ^ Pp = K4 * Y := by
          rw [hY, pow_succ]; ring
        linarith
      have heq : 2 * (C0 ^ 2 * (K3 ^ Pp * (1 + Real.log fpa) ^ Pp) * (2 * C0 * Da / fpa)) =
          4 * C0 ^ 3 * K3 ^ Pp * (Da * (1 + Real.log fpa) ^ Pp) / fpa := by
        field_simp; ring
      rw [heq, div_le_iff₀ hfpa0]
      have h3 : 4 * C0 ^ 3 * K3 ^ Pp * (Da * (1 + Real.log fpa) ^ Pp) ≤
          4 * C0 ^ 3 * K3 ^ Pp * (K4 * Y) :=
        mul_le_mul_of_nonneg_left hDaY' (by positivity)
      have h4 : (4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2) * Y ≤ fpa := by
        have : 0 ≤ (2 * (C0 + 2) * K4 + 1) * Y := by positivity
        nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 hlog2.le
      have h6 : Real.log 2 * ((4 * C0 ^ 3 * K3 ^ Pp * K4 / Real.log 2) * Y) =
          4 * C0 ^ 3 * K3 ^ Pp * (K4 * Y) := by field_simp
      linarith
    linarith
  have hbig : ∀ x : ℝ, g0 ≤ x → (A.test i).geometry.constant ^ 3 *
      (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤ x := by
    intro x hx
    have hx1 : 1 ≤ x := hg01.trans hx
    have hxT : Tb ≤ x := by
      have : 0 ≤ 2 * (high * D + 1) := by positivity
      linarith
    have hlogx := Real.log_nonneg hx1
    calc (A.test i).geometry.constant ^ 3 * (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤
        C0 ^ 3 * (1 + Real.log x) ^ Pp :=
          mul_le_mul (pow_le_pow_left₀ hgC.le hgconst 3) (pow_le_pow_right₀ (by linarith) hPg)
            (by positivity) (by positivity)
      _ ≤ x := hTb x hxT
  have hg2 : 2 + 2 * (g0' / (A.test i).path.rate p a.re) * Da ≤ g0 := by
    have : 2 * (g0' / (A.test i).path.rate p a.re) * Da = 2 * (r0 * Da) := by rw [hr0eq]; ring
    rw [this]
    have : 0 ≤ C0 + 1 + Tb := by linarith
    linarith
  obtain ⟨hgzdrop, hwin⟩ := gap_sub_log_speed_window_of_drop (A.test i).geometry hp horder2 hDa0
    hacommon hzcommon hposa hdrop hwindowfp hg2 hδ hbig
  change g0 - Real.log g0' - 2 * (g0' / (A.test i).path.rate p a.re) * Da - Real.log 2 ≤
    ((A.test i).path.referenceLog qq z.re - fp) -
      Real.log ((A.test i).path.rate qq z.re - (A.test i).path.rate p z.re) at hwin
  change g0 - 2 * (g0' / (A.test i).path.rate p a.re) * Da ≤
    (A.test i).path.referenceLog qq z.re - fp at hgzdrop
  set gz := (A.test i).path.referenceLog qq z.re - fp with hgz'
  set gz' := (A.test i).path.rate qq z.re - (A.test i).path.rate p z.re with hgz''
  have hroomz : ∀ s j, ((A.test i).geometry.room s j).start < z.re := by
    intro s j; rw [(A.test i).geometry.common_start]; exact hzcommon
  have hgz'pos : 0 < gz' := by
    have := (A.test i).geometry.real_rate_order sourceSign qq qq p z.re (hroomz sourceSign qq) hqqp
    linarith
  have h2r : 2 * (g0' / (A.test i).path.rate p a.re) * Da ≤ 2 * (high * D + 1) := by
    have : 2 * (g0' / (A.test i).path.rate p a.re) * Da = 2 * (r0 * Da) := by rw [hr0eq]; ring
    rw [this]; linarith
  have hratio : Real.log κ2 + (g0 - Real.log g0') ≤ gz - Real.log gz' := by
    have h2 : Real.log κ2 = -(2 * (high * D + 1)) - Real.log 2 := by
      rw [hκ2, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    linarith
  -- the source gap is large
  have hgzbig : C0 + 1 ≤ gz := by
    have : 0 ≤ Tb := by linarith
    linarith
  have hgz'1 : 1 ≤ gz' := by
    have hlowz := ((A.test i).geometry.real_gap_bounds sourceSign qq qq p z.re (hroomz sourceSign qq)
      hqqp).1
    have : gz / (A.test i).geometry.constant ≤ gz' := hlowz
    have h2 : 1 ≤ gz / (A.test i).geometry.constant := by
      rw [le_div_iff₀ hgC]; linarith
    linarith
  -- the join gap
  set ft := (A.test i).path.referenceLog t z.re with hftdef
  set fq := (A.test i).path.referenceLog qq z.re with hfqdef
  set Δ := ft - fq with hΔ
  have hΔ0 : 0 ≤ Δ := by have := horderz htq; linarith
  have hspeedt := join_speed_le_preceding (A.test i).geometry htq
    (hK' (A.test i).geometry.polylogPower hPg) hzcommon (fun h => by
      have := hstrictz h; linarith)
  set J := ft - fp with hJ
  have hJeq : J = gz + Δ := by rw [hJ, hgz', hΔ]; ring
  have hJ' : (A.test i).path.rate t z.re - (A.test i).path.rate p z.re =
      ((A.test i).path.rate t z.re - (A.test i).path.rate qq z.re) + gz' := by rw [hgz'']; ring
  have hεt : (A.test i).geometry.epsilon t ≤ εs := by
    rw [Q.epsilon_fixed i t]
    exact Finset.single_le_sum (fun j _ => (Q.epsilon_positive j).le) (Finset.mem_univ t)
  have hεt0 := (A.test i).geometry.epsilon_positive t
  have hexpΔ : 1 ≤ Real.exp (Δ / 2) := Real.one_le_exp (by linarith)
  have hden : (A.test i).geometry.epsilon t +
      ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) ≤
        (εs + 1 + C0 * K') * gz' * Real.exp (Δ / 2) := by
    rw [hJ']
    have h1 : (A.test i).geometry.constant * K' * Real.exp (Δ / 2) ≤ C0 * K' * Real.exp (Δ / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgconst (by linarith)) (by positivity)
    have hGE : 1 ≤ gz' * Real.exp (Δ / 2) := one_le_mul_of_one_le_of_one_le hgz'1 hexpΔ
    have h2 : εs ≤ εs * (gz' * Real.exp (Δ / 2)) := le_mul_of_one_le_right hεs0 hGE
    have h3 : gz' ≤ gz' * Real.exp (Δ / 2) := le_mul_of_one_le_right (by linarith) hexpΔ
    have h4 : C0 * K' * Real.exp (Δ / 2) ≤ C0 * K' * Real.exp (Δ / 2) * gz' :=
      le_mul_of_one_le_right (by positivity) hgz'1
    have hεle := hεt
    linarith
  -- `e^J/(ε + J')` against the target `e^{g0}/g0'`
  have hdenpos : 0 < (A.test i).geometry.epsilon t +
      ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) := by
    have := (A.test i).geometry.real_rate_order sourceSign t t p z.re (hroomz sourceSign t) htp
    linarith
  have hmain : κ2 * c3 * (Real.exp g0 / g0') ≤ Real.exp J / ((A.test i).geometry.epsilon t +
      ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) := by
    have hr := Real.exp_le_exp.mpr hratio
    rw [Real.exp_add, Real.exp_log hκ2pos, Real.exp_sub, Real.exp_log hg0'pos, Real.exp_sub,
      Real.exp_log hgz'pos] at hr
    rw [le_div_iff₀ hdenpos]
    have hJexp : Real.exp J = Real.exp gz * Real.exp Δ := by rw [hJeq, Real.exp_add]
    have hsplitΔ : Real.exp Δ = Real.exp (Δ / 2) * Real.exp (Δ / 2) := by
      rw [← Real.exp_add]; ring_nf
    calc κ2 * c3 * (Real.exp g0 / g0') * ((A.test i).geometry.epsilon t +
          ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
        κ2 * c3 * (Real.exp g0 / g0') * ((εs + 1 + C0 * K') * gz' * Real.exp (Δ / 2)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = (κ2 * (Real.exp g0 / g0')) * gz' * Real.exp (Δ / 2) := by
          rw [hc3]; field_simp
      _ ≤ (Real.exp gz / gz') * gz' * Real.exp (Δ / 2) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hgz'pos.le) (by positivity)
      _ = Real.exp gz * Real.exp (Δ / 2) := by field_simp
      _ ≤ Real.exp J := by
          rw [hJexp, hsplitΔ]
          have hEE : Real.exp (Δ / 2) ≤ Real.exp (Δ / 2) * Real.exp (Δ / 2) :=
            le_mul_of_one_le_right (Real.exp_pos _).le hexpΔ
          have := mul_le_mul_of_nonneg_left hEE (Real.exp_pos gz).le
          linarith
  -- scalar conditions
  have hfp6 : 6 ≤ fp := by linarith
  have hft_ge : fp ≤ ft := horderz htp.le
  have hpolyfix : ∀ x : ℝ, 1 ≤ x → (A.test i).geometry.constant * x *
      (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤ C0 * x * (1 + Real.log x) ^ Pp := by
    intro x hx
    have hlog := Real.log_nonneg hx
    exact mul_le_mul (mul_le_mul_of_nonneg_right hgconst (by linarith))
      (pow_le_pow_right₀ (by linarith) hPg) (pow_nonneg (by linarith) _)
      (mul_nonneg hC0.le (by linarith))
  have hΛt := ((A.test i).geometry.real_rate_bounds sourceSign t t z.re (hroomz sourceSign t)).2.trans
    (hpolyfix ft (by linarith))
  have hΛtpos := (A.test i).geometry.rates_positive sourceSign t z.re (hroomz sourceSign t)
  have hJt : Real.exp (ft / 2) ≤ (A.test i).path.joinCost t z.re := by
    have := hT₂ ft ((A.test i).path.rate t z.re) (by
      have : T₂ ≤ fLevel := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith) hΛtpos hΛt
    simpa [FreePath.joinCost, FreePath.scale] using this
  have hΔZ : ‖((A.test i).geometry.determination sourceSign
      ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt⟩).scale p z -
      ((A.test i).geometry.determination sourceSign t).scale p z‖ ≤ 1 := by
    apply hunit i sourceSign t htp z hcollar
      ((B.far).packet_ready i z.re (B.ready i z hzfull)) horderz (by linarith)
    have hT4 := hT₄ (fp / 2) (by
      have : 2 * T₄ ≤ fLevel := (le_max_left _ _).trans (le_max_right _ _)
      linarith)
    simp only [pow_zero, mul_one, div_one, one_mul] at hT4
    have hexp : Real.exp (fp / 2) ≤ (A.test i).path.joinCost t z.re :=
      (Real.exp_le_exp.mpr (by linarith)).trans hJt
    have := mul_le_mul_of_nonneg_left hexp hjp.le
    linarith
  set Φ := c * Real.exp g0 / g0' with hΦdef
  have hΦ0 : 0 ≤ Φ := by positivity
  have hΦbound : Φ ≤ (G.sourcePrecision / (2 * Kt)) * (Real.exp J /
      ((A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) := by
    have heq : Φ = (G.sourcePrecision / (2 * Kt)) * (κ2 * c3 * (Real.exp g0 / g0')) := by
      rw [hΦdef, hc]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hmain (by positivity)
  have hcond₁ : Φ * (Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) *
      ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) ≤
      G.sourcePrecision / 2 * Real.exp (ft - fp) := by
    have hK : Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) ≤ Kt :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
    calc Φ * (Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) *
        ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) ≤
        (G.sourcePrecision / (2 * Kt)) * (Real.exp J / ((A.test i).geometry.epsilon t +
          ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) *
          (Kt * ((A.test i).geometry.epsilon t +
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) := by
          apply mul_le_mul hΦbound (mul_le_mul_of_nonneg_right hK hdenpos.le) (by positivity)
            (by positivity)
      _ = G.sourcePrecision / 2 * Real.exp (ft - fp) := by
          rw [hJ]; field_simp
  have hcond₂ : Φ * (2 + |B.sideWeight| * (m : ℝ)) ≤
      G.sourcePrecision / 2 * (A.test i).path.joinCost t z.re := by
    have hΛp := ((A.test i).geometry.real_rate_bounds sourceSign p p z.re (hroomz sourceSign p)).2.trans
      (hpolyfix fp (by linarith))
    have hεinvt : 1 / (A.test i).geometry.epsilon t ≤ εinv := by
      rw [Q.epsilon_fixed i t]
      exact Finset.single_le_sum (fun j _ => (one_div_pos.mpr (Q.epsilon_positive j)).le)
        (Finset.mem_univ t)
    -- `e^J/(ε + J') ≤ e^{-f_p}(Λ_p/ε + 1) J_t`
    have hΛp0 := (A.test i).geometry.rates_positive sourceSign p z.re (hroomz sourceSign p)
    have hJ'0 : 0 ≤ (A.test i).path.rate t z.re - (A.test i).path.rate p z.re := by
      have := (A.test i).geometry.real_rate_order sourceSign t t p z.re (hroomz sourceSign t) htp
      linarith
    have hratioJt : Real.exp J / ((A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
          Real.exp (-fp) * ((A.test i).path.rate p z.re * εinv + 1) *
            (A.test i).path.joinCost t z.re := by
      have hJt_eq : (A.test i).path.joinCost t z.re = Real.exp ft / (A.test i).path.rate t z.re := rfl
      rw [hJt_eq, div_le_iff₀ hdenpos]
      have hexpJ : Real.exp J = Real.exp (-fp) * Real.exp ft := by
        rw [← Real.exp_add, hJ]; ring_nf
      have hkey : (A.test i).path.rate t z.re ≤ ((A.test i).path.rate p z.re * εinv + 1) *
          ((A.test i).geometry.epsilon t +
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) := by
        have h1 : (A.test i).path.rate p z.re ≤ (A.test i).path.rate p z.re * εinv *
            (A.test i).geometry.epsilon t := by
          have := mul_le_mul_of_nonneg_left hεinvt hΛp0.le
          rw [mul_one_div, div_le_iff₀ hεt0] at this
          linarith
        have hn1 : 0 ≤ (A.test i).path.rate p z.re * εinv *
            ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) :=
          mul_nonneg (mul_nonneg hΛp0.le hεinv0) hJ'0
        linarith
      rw [hexpJ]
      have hpos1 : 0 < Real.exp (-fp) * Real.exp ft := by positivity
      calc Real.exp (-fp) * Real.exp ft = Real.exp (-fp) * Real.exp ft /
            (A.test i).path.rate t z.re * (A.test i).path.rate t z.re := by field_simp
        _ ≤ Real.exp (-fp) * Real.exp ft / (A.test i).path.rate t z.re *
            (((A.test i).path.rate p z.re * εinv + 1) * ((A.test i).geometry.epsilon t +
              ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = _ := by ring
    have hsmall : (2 + W' * (m : ℝ)) * ((A.test i).path.rate p z.re * εinv + 1) ≤
        Kt * Real.exp fp := by
      have hTi' := hTi fp (by
        have : Ti ≤ fLevel := (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
        linarith)
      have hlogfp := Real.log_nonneg (by linarith : (1:ℝ) ≤ fp)
      have hpoly1 : 1 ≤ fp * (1 + Real.log fp) ^ Pp :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
      have h1 : (A.test i).path.rate p z.re * εinv + 1 ≤ (C0 * εinv + 1) * (fp * (1 + Real.log fp) ^ Pp) := by
        have := mul_le_mul_of_nonneg_right hΛp hεinv0
        linarith
      have h2 : (2 + W' * (m : ℝ)) * ((C0 * εinv + 1) * (fp * (1 + Real.log fp) ^ Pp)) ≤
          Kt * Real.exp fp := by
        have heq : (2 + W' * (m : ℝ)) * ((C0 * εinv + 1) * (fp * (1 + Real.log fp) ^ Pp)) =
            Kt / 2 * ((2 * (2 + W' * (m : ℝ)) * (C0 * εinv + 1) / Kt) * fp * (1 + Real.log fp) ^ Pp) := by
          field_simp
        rw [heq]
        have h3 : (2 * (2 + W' * (m : ℝ)) * (C0 * εinv + 1) / Kt) * fp * (1 + Real.log fp) ^ Pp ≤
            Real.exp fp := by
          have hpos : 0 ≤ fp * (1 + Real.log fp) ^ Pp := by positivity
          linarith
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ Kt / 2)
        have hKe : 0 ≤ Kt * Real.exp fp := by positivity
        linarith
      have h0 : 0 ≤ 2 + W' * (m : ℝ) := by positivity
      exact (mul_le_mul_of_nonneg_left h1 h0).trans h2
    have hJt0 : 0 ≤ (A.test i).path.joinCost t z.re := (Real.exp_pos _).le.trans hJt
    calc Φ * (2 + |B.sideWeight| * (m : ℝ)) ≤
        (G.sourcePrecision / (2 * Kt)) * (Real.exp (-fp) * ((A.test i).path.rate p z.re * εinv + 1) *
          (A.test i).path.joinCost t z.re) * (2 + W' * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (hΦbound.trans (mul_le_mul_of_nonneg_left hratioJt
            (by positivity))) (by positivity)
      _ = G.sourcePrecision / (2 * Kt) * Real.exp (-fp) *
          ((2 + W' * (m : ℝ)) * ((A.test i).path.rate p z.re * εinv + 1)) *
            (A.test i).path.joinCost t z.re := by ring
      _ ≤ G.sourcePrecision / (2 * Kt) * Real.exp (-fp) * (Kt * Real.exp fp) *
            (A.test i).path.joinCost t z.re := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity)) hJt0
      _ = G.sourcePrecision / 2 * (A.test i).path.joinCost t z.re := by
          rw [Real.exp_neg]; field_simp
  exact join_source_ratio_core B ht hmech hz hnz herrz herrBz hfp6 htp hΔZ hΦ0 hcond₁ hcond₂

end Hilbert16.Separation

#print axioms Hilbert16.Separation.gap_sub_log_speed_window
#print axioms Hilbert16.Separation.exists_bounded_central_slope_ratio_join_of_window
#print axioms Hilbert16.Separation.exists_bounded_slope_ratio_join_of_window
