import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
/-!
# Backward windows for reference logarithms and gaps

Source: 03-separation.tex:556–630,700–712.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem hasDerivAt_referenceLog (P : FreePath F) (i : Fin m) (u : ℝ) :
    HasDerivAt (P.referenceLog i) (P.rate i u) u :=
  ((P.referenceLog_smooth i).differentiable (by simp)).differentiableAt.hasDerivAt

theorem rate_pos_of_commonStart_lt (geometry : AngularGeometry P) (i : Fin m) {u : ℝ}
    (hu : geometry.commonStart < u) : 0 < P.rate i u :=
  geometry.rates_positive true i u (by rw [geometry.common_start]; exact hu)

/-- Reference logarithms increase after the common start. -/
theorem referenceLog_strictMonoOn (geometry : AngularGeometry P) (i : Fin m) :
    StrictMonoOn (P.referenceLog i) (Ioi geometry.commonStart) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun u _ => (hasDerivAt_referenceLog P i u).continuousAt.continuousWithinAt)
  intro u hu
  rw [interior_Ioi] at hu
  rw [(hasDerivAt_referenceLog P i u).deriv]
  exact rate_pos_of_commonStart_lt geometry i hu

/-- Ordered gaps increase after the common start. -/
theorem gap_strictMonoOn (geometry : AngularGeometry P) {i l : Fin m} (hil : i < l) :
    StrictMonoOn (fun u => P.referenceLog i u - P.referenceLog l u)
      (Ioi geometry.commonStart) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun u _ => ((hasDerivAt_referenceLog P i u).sub
      (hasDerivAt_referenceLog P l u)).continuousAt.continuousWithinAt)
  intro u hu
  rw [interior_Ioi] at hu
  rw [((hasDerivAt_referenceLog P i u).sub (hasDerivAt_referenceLog P l u)).deriv]
  have := geometry.real_rate_order true i i l u (by rw [geometry.common_start]; exact hu) hil
  linarith

/-- A reference logarithm grows at least at a fixed fraction of its value. -/
theorem referenceLog_sub_ge (geometry : AngularGeometry P) (i : Fin m) {s u : ℝ}
    (hs : geometry.commonStart < s) (hsu : s ≤ u) :
    P.referenceLog i s / geometry.constant * (u - s) ≤
      P.referenceLog i u - P.referenceLog i s := by
  have hmono := referenceLog_strictMonoOn geometry i
  apply (convex_Icc s u).mul_sub_le_image_sub_of_le_deriv
    (fun v _ => (hasDerivAt_referenceLog P i v).continuousAt.continuousWithinAt)
    (fun v _ => (hasDerivAt_referenceLog P i v).differentiableAt.differentiableWithinAt)
  · intro v hv
    rw [interior_Icc] at hv
    rw [(hasDerivAt_referenceLog P i v).deriv]
    have hv0 : geometry.commonStart < v := hs.trans hv.1
    have hrate := (geometry.real_rate_bounds true i i v
      (by rw [geometry.common_start]; exact hv0)).1
    have hle : P.referenceLog i s ≤ P.referenceLog i v := (hmono hs hv0 hv.1).le
    exact (div_le_div_of_nonneg_right hle geometry.constant_positive.le).trans hrate
  · exact ⟨le_rfl, hsu⟩
  · exact ⟨hsu, le_rfl⟩
  · exact hsu

/-- On an interval where an adjacent gap is positive, its logarithm loses at
most a fixed multiple of the next logarithm backward. -/
theorem adjacent_gap_log_le (geometry : AngularGeometry P) (i : Fin m) (hi : i.val + 1 < m)
    {s u : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u)
    (hpos : ∀ v ∈ Icc s u, 0 < P.referenceLog i v - P.referenceLog ⟨i.val + 1, hi⟩ v) :
    Real.log (P.referenceLog i u - P.referenceLog ⟨i.val + 1, hi⟩ u) -
        geometry.constant * P.referenceLog ⟨i.val + 1, hi⟩ u ≤
      Real.log (P.referenceLog i s - P.referenceLog ⟨i.val + 1, hi⟩ s) -
        geometry.constant * P.referenceLog ⟨i.val + 1, hi⟩ s := by
  set nx : Fin m := ⟨i.val + 1, hi⟩ with hnx
  have hderiv (v : ℝ) (hv : v ∈ Icc s u) :
      HasDerivAt (fun w => Real.log (P.referenceLog i w - P.referenceLog nx w) -
          geometry.constant * P.referenceLog nx w)
        ((P.rate i v - P.rate nx v) / (P.referenceLog i v - P.referenceLog nx v) -
          geometry.constant * P.rate nx v) v := by
    have hg := (hasDerivAt_referenceLog P i v).sub (hasDerivAt_referenceLog P nx v)
    exact (hg.log (hpos v hv).ne').sub ((hasDerivAt_referenceLog P nx v).const_mul _)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s u)
    (fun v hv => (hderiv v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hderiv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    (by
      intro v hv
      have hv' := interior_subset hv
      rw [(hderiv v hv').deriv]
      have hv0 : geometry.commonStart < v := hs.trans_le hv'.1
      have hrel := geometry.relative_gap_speed true i i hi v
        (by rw [geometry.common_start]; exact hv0)
      linarith)
  exact hanti ⟨le_rfl, hsu⟩ ⟨hsu, le_rfl⟩ hsu

/-- Adjacent gaps stay positive backward, with a logarithmic Grönwall loss in
the next logarithm. Source: 03-separation.tex:574–616, 700–712. -/
theorem adjacent_gap_backward (geometry : AngularGeometry P) (i : Fin m) (hi : i.val + 1 < m)
    {s u : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u)
    (hgu : 0 < P.referenceLog i u - P.referenceLog ⟨i.val + 1, hi⟩ u) :
    0 < P.referenceLog i s - P.referenceLog ⟨i.val + 1, hi⟩ s ∧
      (P.referenceLog i u - P.referenceLog ⟨i.val + 1, hi⟩ u) *
          Real.exp (-(geometry.constant * (P.referenceLog ⟨i.val + 1, hi⟩ u -
            P.referenceLog ⟨i.val + 1, hi⟩ s))) ≤
        P.referenceLog i s - P.referenceLog ⟨i.val + 1, hi⟩ s := by
  set nx : Fin m := ⟨i.val + 1, hi⟩ with hnx
  set g : ℝ → ℝ := fun v => P.referenceLog i v - P.referenceLog nx v with hg
  have hilt : i < nx := by change i.val < i.val + 1; omega
  have hgmono := gap_strictMonoOn geometry hilt
  have hfmono := referenceLog_strictMonoOn geometry nx
  have hC := geometry.constant_positive
  have hgcont : Continuous g := ((P.referenceLog_smooth i).continuous).sub
    ((P.referenceLog_smooth nx).continuous)
  -- the logarithmic bound on any positive terminal interval
  have hbound : ∀ v, s ≤ v → v ≤ u → (∀ w ∈ Icc v u, 0 < g w) →
      g u * Real.exp (-(geometry.constant * (P.referenceLog nx u - P.referenceLog nx v))) ≤ g v := by
    intro v hsv hvu hpos
    have hv0 : geometry.commonStart < v := hs.trans_le hsv
    have hlog := adjacent_gap_log_le geometry i hi hv0 hvu hpos
    have hgv := hpos v ⟨le_rfl, hvu⟩
    have := Real.exp_le_exp.mpr (show Real.log (g u) -
        geometry.constant * (P.referenceLog nx u - P.referenceLog nx v) ≤ Real.log (g v) by
      linarith)
    rwa [Real.exp_sub, Real.exp_log hgu, Real.exp_log hgv, div_eq_mul_inv, ← Real.exp_neg] at this
  -- positivity at the left end
  have hgs : 0 < g s := by
    by_contra hneg'
    have hneg := not_lt.mp hneg'
    obtain ⟨v0, hv0, hgv0⟩ := intermediate_value_Icc hsu hgcont.continuousOn ⟨hneg, hgu.le⟩
    have hv0u : v0 < u := lt_of_le_of_ne hv0.2 (by rintro rfl; linarith)
    have hv0c : geometry.commonStart < v0 := hs.trans_le hv0.1
    set κ := g u * Real.exp (-(geometry.constant * (P.referenceLog nx u - P.referenceLog nx v0)))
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
      have hexp : Real.exp (-(geometry.constant * (P.referenceLog nx u - P.referenceLog nx v0))) ≤
          Real.exp (-(geometry.constant * (P.referenceLog nx u - P.referenceLog nx v))) :=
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

end Hilbert16.PackageProofs.SourceRatios
