import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.SourceWindows
/-! # Backward windows with a relative gap speed which is a number

The backward Grönwall loss of an adjacent gap (`adjacent_gap_backward`) and the fraction kept by the outer gap at a
source point (`source_window`) read the constant of the geometry only through the relative gap speed
`(Λ_i - Λ_{i+1})/(f_i - f_{i+1}) ≤ C Λ_{i+1}`. Given a number `N` with that bound on the window, the loss is
`N` times the drop of the next logarithm (`adjacent_gap_backward_of_speed`) and the fraction is `e^{-N D}`
(`source_window_of_speed`). Source: `02-flags.tex:380–497`; `03-separation.tex:574–616, 700–712`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

namespace Hilbert16.CleanRoom

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- On an interval where an adjacent gap is positive and its relative speed is at most `N` times the next rate, its
logarithm loses at most `N` times the next logarithm backward. -/
theorem adjacent_gap_log_le_of_speed (geometry : AngularGeometry P) (N : ℝ) (i : Fin m) (hi : i.val + 1 < m)
    {s u : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u)
    (hpos : ∀ v ∈ Icc s u, 0 < P.referenceLog i v - P.referenceLog ⟨i.val + 1, hi⟩ v)
    (hspeed : ∀ v ∈ Icc s u, (P.rate i v - P.rate ⟨i.val + 1, hi⟩ v) /
      (P.referenceLog i v - P.referenceLog ⟨i.val + 1, hi⟩ v) ≤ N * P.rate ⟨i.val + 1, hi⟩ v) :
    Real.log (P.referenceLog i u - P.referenceLog ⟨i.val + 1, hi⟩ u) -
        N * P.referenceLog ⟨i.val + 1, hi⟩ u ≤
      Real.log (P.referenceLog i s - P.referenceLog ⟨i.val + 1, hi⟩ s) -
        N * P.referenceLog ⟨i.val + 1, hi⟩ s := by
  set nx : Fin m := ⟨i.val + 1, hi⟩ with hnx
  have hderiv (v : ℝ) (hv : v ∈ Icc s u) :
      HasDerivAt (fun w => Real.log (P.referenceLog i w - P.referenceLog nx w) -
          N * P.referenceLog nx w)
        ((P.rate i v - P.rate nx v) / (P.referenceLog i v - P.referenceLog nx v) -
          N * P.rate nx v) v := by
    have hg := (hasDerivAt_referenceLog P i v).sub (hasDerivAt_referenceLog P nx v)
    exact (hg.log (hpos v hv).ne').sub ((hasDerivAt_referenceLog P nx v).const_mul _)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s u)
    (fun v hv => (hderiv v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hderiv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    (by
      intro v hv
      have hv' := interior_subset hv
      rw [(hderiv v hv').deriv]
      have hrel := hspeed v hv'
      linarith)
  exact hanti ⟨le_rfl, hsu⟩ ⟨hsu, le_rfl⟩ hsu

/-- Adjacent gaps stay positive backward, with a Grönwall loss of `N` times the next logarithm where the relative gap
speed is at most `N` times the next rate. Source: `03-separation.tex:574–616, 700–712`. -/
theorem adjacent_gap_backward_of_speed (geometry : AngularGeometry P) (N : ℝ) (hN : 0 ≤ N) (i : Fin m)
    (hi : i.val + 1 < m) {s u : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u)
    (hgu : 0 < P.referenceLog i u - P.referenceLog ⟨i.val + 1, hi⟩ u)
    (hspeed : ∀ v ∈ Icc s u, (P.rate i v - P.rate ⟨i.val + 1, hi⟩ v) /
      (P.referenceLog i v - P.referenceLog ⟨i.val + 1, hi⟩ v) ≤ N * P.rate ⟨i.val + 1, hi⟩ v) :
    0 < P.referenceLog i s - P.referenceLog ⟨i.val + 1, hi⟩ s ∧
      (P.referenceLog i u - P.referenceLog ⟨i.val + 1, hi⟩ u) *
          Real.exp (-(N * (P.referenceLog ⟨i.val + 1, hi⟩ u -
            P.referenceLog ⟨i.val + 1, hi⟩ s))) ≤
        P.referenceLog i s - P.referenceLog ⟨i.val + 1, hi⟩ s := by
  set nx : Fin m := ⟨i.val + 1, hi⟩ with hnx
  set g : ℝ → ℝ := fun v => P.referenceLog i v - P.referenceLog nx v with hg
  have hilt : i < nx := by change i.val < i.val + 1; omega
  have hgmono := gap_strictMonoOn geometry hilt
  have hfmono := referenceLog_strictMonoOn geometry nx
  have hgcont : Continuous g := ((P.referenceLog_smooth i).continuous).sub
    ((P.referenceLog_smooth nx).continuous)
  -- the logarithmic bound on any positive terminal interval
  have hbound : ∀ v, s ≤ v → v ≤ u → (∀ w ∈ Icc v u, 0 < g w) →
      g u * Real.exp (-(N * (P.referenceLog nx u - P.referenceLog nx v))) ≤ g v := by
    intro v hsv hvu hpos
    have hv0 : geometry.commonStart < v := hs.trans_le hsv
    have hlog := adjacent_gap_log_le_of_speed geometry N i hi hv0 hvu hpos
      (fun w hw => hspeed w ⟨hsv.trans hw.1, hw.2⟩)
    have hgv := hpos v ⟨le_rfl, hvu⟩
    have := Real.exp_le_exp.mpr (show Real.log (g u) -
        N * (P.referenceLog nx u - P.referenceLog nx v) ≤ Real.log (g v) by
      linarith)
    rwa [Real.exp_sub, Real.exp_log hgu, Real.exp_log hgv, div_eq_mul_inv, ← Real.exp_neg] at this
  -- positivity at the left end
  have hgs : 0 < g s := by
    by_contra hneg'
    have hneg := not_lt.mp hneg'
    obtain ⟨v0, hv0, hgv0⟩ := intermediate_value_Icc hsu hgcont.continuousOn ⟨hneg, hgu.le⟩
    have hv0u : v0 < u := lt_of_le_of_ne hv0.2 (by rintro rfl; linarith)
    have hv0c : geometry.commonStart < v0 := hs.trans_le hv0.1
    set κ := g u * Real.exp (-(N * (P.referenceLog nx u - P.referenceLog nx v0)))
      with hκ
    have hκpos : 0 < κ := mul_pos hgu (Real.exp_pos _)
    have hev : ∀ᶠ v in 𝓝[>] v0, κ ≤ g v := by
      filter_upwards [Ioo_mem_nhdsGT hv0u] with v hv
      have hvc : geometry.commonStart < v := hv0c.trans hv.1
      have hpos : ∀ w ∈ Icc v u, 0 < g w := by
        intro w hw
        have hwc : geometry.commonStart < w := hvc.trans_le hw.1
        have := hgmono hv0c hwc (hv.1.trans_le hw.1)
        change g v0 < g w at this
        linarith
      have hb := hbound v (hv0.1.trans hv.1.le) hv.2.le hpos
      have hfle : P.referenceLog nx v0 ≤ P.referenceLog nx v := (hfmono hv0c hvc hv.1).le
      have hexp : Real.exp (-(N * (P.referenceLog nx u - P.referenceLog nx v0))) ≤
          Real.exp (-(N * (P.referenceLog nx u - P.referenceLog nx v))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_left hexp hgu.le).trans hb
    have hlim : Tendsto g (𝓝[>] v0) (𝓝 (g v0)) :=
      hgcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hlim hev
    linarith
  refine ⟨hgs, hbound s le_rfl hsu ?_⟩
  intro w hw
  rcases eq_or_lt_of_le hw.1 with h | h
  · rw [← h]; exact hgs
  · have := hgmono hs (hs.trans h) h
    change g s < g w at this
    linarith

/-- A bounded drop of the outer logarithm confines a source point to a short backward window with positive adjacent
gaps; where the relative speed of the outer adjacent gap is at most `N` times the outer rate, that gap keeps the
fraction `e^{-N D}`. -/
theorem source_window_of_speed (geometry : AngularGeometry P) (N : ℝ) (hN : 0 ≤ N) {p : Fin m} (hp : 0 < p.val)
    {ua uz D : ℝ} (hD : 0 ≤ D) (hua : geometry.commonStart < ua)
    (hza : geometry.commonStart < uz)
    (hpos : ∀ (i : Fin m) (hi : i.val + 1 < m),
      0 < P.referenceLog i ua - P.referenceLog ⟨i.val + 1, hi⟩ ua)
    (hdrop : P.referenceLog p ua - P.referenceLog p uz ≤ D)
    (hfp : geometry.constant * D + 1 ≤ P.referenceLog p uz)
    (hspeed : ∀ v ∈ Icc uz ua, (P.rate ⟨p.val - 1, by omega⟩ v - P.rate p v) /
      (P.referenceLog ⟨p.val - 1, by omega⟩ v - P.referenceLog p v) ≤ N * P.rate p v) :
    ua - 1 ≤ uz ∧
      (∀ (i : Fin m) (hi : i.val + 1 < m),
        0 < P.referenceLog i uz - P.referenceLog ⟨i.val + 1, hi⟩ uz) ∧
      (P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua) *
          Real.exp (-(N * D)) ≤
        P.referenceLog ⟨p.val - 1, by omega⟩ uz - P.referenceLog p uz := by
  have hC := geometry.constant_positive
  have hq1 : (⟨p.val - 1, by omega⟩ : Fin m).val + 1 < m := by
    have := p.isLt; change p.val - 1 + 1 < m; omega
  have hqp : (⟨(⟨p.val - 1, by omega⟩ : Fin m).val + 1, hq1⟩ : Fin m) = p := by
    apply Fin.ext; change p.val - 1 + 1 = p.val; omega
  have hgq := hpos ⟨p.val - 1, by omega⟩ hq1
  rw [hqp] at hgq
  rcases le_or_gt ua uz with hfwd | hbwd
  · -- forward: everything increases
    refine ⟨by linarith, ?_, ?_⟩
    · intro i hi
      rcases eq_or_lt_of_le hfwd with h | h
      · rw [← h]; exact hpos i hi
      · have := gap_strictMonoOn geometry (show i < ⟨i.val + 1, hi⟩ from by
          change i.val < i.val + 1; omega) hua (hua.trans h) h
        simp only at this
        linarith [hpos i hi]
    · have hle : P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua ≤
          P.referenceLog ⟨p.val - 1, by omega⟩ uz - P.referenceLog p uz := by
        rcases eq_or_lt_of_le hfwd with h | h
        · rw [h]
        · have hlt : (⟨p.val - 1, by omega⟩ : Fin m) < p := by
            change p.val - 1 < p.val; omega
          exact (gap_strictMonoOn geometry hlt hua (hua.trans h) h).le
      have hexp : Real.exp (-(N * D)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
  · -- backward: a short window
    have hfpos : 0 < P.referenceLog p uz := by nlinarith
    have hstep := referenceLog_sub_ge geometry p hza hbwd.le
    have hwindow : ua - uz ≤ 1 := by
      have h1 : P.referenceLog p uz / geometry.constant * (ua - uz) ≤ D := by linarith
      have h2 : geometry.constant * D < P.referenceLog p uz := by linarith
      by_contra hc
      have hc' := not_le.mp hc
      have h3 : P.referenceLog p uz / geometry.constant * 1 <
          P.referenceLog p uz / geometry.constant * (ua - uz) :=
        mul_lt_mul_of_pos_left hc' (div_pos hfpos hC)
      have h4 : D < P.referenceLog p uz / geometry.constant := by
        rw [lt_div_iff₀ hC]; linarith
      linarith
    refine ⟨by linarith, ?_, ?_⟩
    · intro i hi
      exact (adjacent_gap_backward geometry i hi hza hbwd.le (hpos i hi)).1
    · have h := (adjacent_gap_backward_of_speed geometry N hN ⟨p.val - 1, by omega⟩ hq1 hza hbwd.le
        (by rw [hqp]; exact hgq) (fun v hv => by rw [hqp]; exact hspeed v hv)).2
      rw [hqp] at h
      have hexp : Real.exp (-(N * D)) ≤
          Real.exp (-(N * (P.referenceLog p ua - P.referenceLog p uz))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_left hexp hgq.le).trans h

/-- The source window with the speed number given past a level `L₀` of the next logarithm and of the gap: when the
target lies `D` above that level in the outer logarithm and its outer gap, after the loss `e^{-C D}` of the geometry,
is above it as well, the whole window is past the level and the outer gap keeps the fraction `e^{-N D}`. -/
theorem source_window_of_levels (geometry : AngularGeometry P) (N L₀ : ℝ) (hN : 0 ≤ N) {p : Fin m}
    (hp : 0 < p.val) {ua uz D : ℝ} (hD : 0 ≤ D) (hua : geometry.commonStart < ua)
    (hza : geometry.commonStart < uz)
    (hpos : ∀ (i : Fin m) (hi : i.val + 1 < m),
      0 < P.referenceLog i ua - P.referenceLog ⟨i.val + 1, hi⟩ ua)
    (hdrop : P.referenceLog p ua - P.referenceLog p uz ≤ D)
    (hfp : geometry.constant * D + 1 ≤ P.referenceLog p uz)
    (hspeed : ∀ (j : Fin m) (hj : j.val + 1 < m) u, geometry.commonStart < u →
      L₀ ≤ P.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ P.referenceLog j u - P.referenceLog ⟨j.val + 1, hj⟩ u →
      (P.rate j u - P.rate ⟨j.val + 1, hj⟩ u) / (P.referenceLog j u - P.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * P.rate ⟨j.val + 1, hj⟩ u)
    (hLf : L₀ + D ≤ P.referenceLog p ua)
    (hLg : L₀ ≤ (P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua) *
      Real.exp (-(geometry.constant * D))) :
    ua - 1 ≤ uz ∧
      (∀ (i : Fin m) (hi : i.val + 1 < m),
        0 < P.referenceLog i uz - P.referenceLog ⟨i.val + 1, hi⟩ uz) ∧
      (P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua) * Real.exp (-(N * D)) ≤
        P.referenceLog ⟨p.val - 1, by omega⟩ uz - P.referenceLog p uz := by
  obtain ⟨hwin, hposz, hgzC⟩ := source_window geometry hp hD hua hza hpos hdrop hfp
  have hq1 : (⟨p.val - 1, by omega⟩ : Fin m).val + 1 < m := by
    have := p.isLt; change p.val - 1 + 1 < m; omega
  have hqp : (⟨(⟨p.val - 1, by omega⟩ : Fin m).val + 1, hq1⟩ : Fin m) = p := by
    apply Fin.ext; change p.val - 1 + 1 = p.val; omega
  have hqlt : (⟨p.val - 1, by omega⟩ : Fin m) < p := by change p.val - 1 < p.val; omega
  refine ⟨hwin, hposz, (source_window_of_speed geometry N hN hp hD hua hza hpos hdrop hfp ?_).2.2⟩
  intro v hv
  have hv0 : geometry.commonStart < v := hza.trans_le hv.1
  have hfv : L₀ ≤ P.referenceLog p v := by
    have h1 := (referenceLog_strictMonoOn geometry p).monotoneOn hza hv0 hv.1
    linarith
  have hgv : L₀ ≤ P.referenceLog ⟨p.val - 1, by omega⟩ v - P.referenceLog p v := by
    have h1 := (gap_strictMonoOn geometry hqlt).monotoneOn hza hv0 hv.1
    linarith
  have h := hspeed ⟨p.val - 1, by omega⟩ hq1 v hv0 (by rw [hqp]; exact hfv) (by rw [hqp]; exact hgv)
  rw [hqp] at h
  exact h

#print axioms adjacent_gap_log_le_of_speed
#print axioms adjacent_gap_backward_of_speed
#print axioms source_window_of_speed
#print axioms source_window_of_levels

end Hilbert16.CleanRoom
