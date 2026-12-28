import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.UniformSpace.HeineCantor
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ScalarLimit
import Hilbert16.TerminalAnnuli.ScalarExistence
/-! # Reference trajectories from compact original state tubes

Analyticity on a larger state tube supplies a bounded Lipschitz extension.
Parameter convergence then passes the original closed state bound to an
actual reference trajectory. Source: 10-terminal.tex:973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.TerminalAnnuli
open scoped Topology NNReal

/-- A limiting parameter inherits a full-interval reference solution from
the original trajectories in a common smaller closed state tube. -/
theorem compact_scalar_reference {p : ℕ}
    (D : Set ((Fin p → ℝ) × ℝ × ℝ)) (f : (Fin p → ℝ) × ℝ × ℝ → ℝ)
    (hD : IsOpen D) (hf : AnalyticOnNhd ℝ f D)
    (p₀ : Fin p → ℝ) (pn : ℕ → Fin p → ℝ) (hp : Tendsto pn atTop (𝓝 p₀))
    (y : ℕ → ℝ → ℝ) (v c r R : ℝ) (hr : 0 ≤ r) (hrR : r < R)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (c - R) (c + R), (p₀, t, u) ∈ D)
    (hder : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (y n) (f (pn n, t, y n t)) t)
    (hinput : Tendsto (fun n => y n 0) atTop (𝓝 v))
    (htube : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, |y n t - c| ≤ r) :
    ∃ z : ℝ → ℝ, z 0 = v ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt z (f (p₀, t, z t)) t ∧ |z t - c| ≤ r := by
  let A := Icc (0 : ℝ) 1 ×ˢ Icc (c - R) (c + R)
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have hsub : ({p₀} : Set (Fin p → ℝ)) ×ˢ A ⊆ D := by
    rintro ⟨q, t, u⟩ ⟨hq, ht, hu⟩
    simp only [mem_singleton_iff] at hq
    subst q
    exact hroom t ht u hu
  obtain ⟨U, V, hU, _, hpU, hAV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hA hD hsub
  have hpU₀ : p₀ ∈ U := hpU (mem_singleton p₀)
  let tc := scalarClamp 0 1 zero_le_one
  have hab : c - R ≤ c + R := by linarith only [hr, hrR]
  let cl := scalarClamp (c - R) (c + R) hab
  have htc : ∀ t, tc t ∈ Icc (0 : ℝ) 1 := scalarClamp_mem 0 1 zero_le_one
  have hcl : ∀ u, cl u ∈ Icc (c - R) (c + R) := scalarClamp_mem _ _ hab
  let g := fun t u => f (p₀, tc t, cl u)
  have hs : AnalyticOnNhd ℝ (fun w : ℝ × ℝ => f (p₀, w)) A := by
    intro w hw
    exact (hf _ (hroom w.1 hw.1 w.2 hw.2)).comp (analyticAt_const.prod analyticAt_id)
  obtain ⟨K, hK⟩ := hs.contDiffOn_of_completeSpace.exists_lipschitzOnWith
    (n := 1) (by decide) ((convex_Icc _ _).prod (convex_Icc _ _)) hA
  have hLip : ∀ t, LipschitzWith K (g t) := by
    intro t
    apply LipschitzWith.of_dist_le_mul
    intro u w
    have h := hK.dist_le_mul (tc t, cl u) ⟨htc t, hcl u⟩ (tc t, cl w) ⟨htc t, hcl w⟩
    have hcw : dist (cl u) (cl w) ≤ dist u w := by
      simpa only [NNReal.coe_one, one_mul] using
        (scalarClamp_lipschitz (c - R) (c + R) hab).dist_le_mul u w
    simp only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hcw K.coe_nonneg)
  obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn hs.continuousOn
  let L : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ u, |g t u| ≤ L := by
    intro t _ u
    exact (hB (tc t, cl u) ⟨htc t, hcl u⟩).trans (le_max_left _ _)
  have hcont : ∀ u, ContinuousOn (fun t => g t u) (Icc (-1 : ℝ) 2) := by
    intro u
    have hpath : Continuous (fun t : ℝ => (tc t, cl u)) :=
      (scalarClamp_lipschitz 0 1 zero_le_one).continuous.prodMk continuous_const
    exact (hs.continuousOn.comp_continuous hpath (fun t => ⟨htc t, hcl u⟩)).continuousOn
  have hfun : ContinuousOn (fun w : (Fin p → ℝ) × A => f (w.1, w.2)) (U ×ˢ univ) := by
    intro w hw
    have hm := hUV (show (w.1, (w.2 : ℝ × ℝ)) ∈ U ×ˢ V from ⟨hw.1, hAV w.2.property⟩)
    have hpath : ContinuousAt
        (fun u : (Fin p → ℝ) × A => (u.1, (u.2 : ℝ × ℝ))) w := by fun_prop
    exact ((hf _ hm).continuousAt.comp (f := fun u : (Fin p → ℝ) × A =>
      (u.1, (u.2 : ℝ × ℝ))) hpath).continuousWithinAt
  have hu := ContinuousOn.tendstoUniformly
    (f := fun q (a : A) => f (q, (a : ℝ × ℝ))) (hU.mem_nhds hpU₀) hfun
  have happ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (0 : ℝ) 1, dist (f (pn n, t, y n t)) (g t (y n t)) ≤ ε := by
    intro ε hε
    have he := hp.eventually (hu _ (Metric.dist_mem_uniformity hε))
    filter_upwards [he, htube] with n hn hny
    intro t ht
    have hy : y n t ∈ Icc (c - R) (c + R) := by
      have hb := abs_le.mp (hny t ht)
      constructor <;> linarith only [hb.1, hb.2, hrR]
    have h := hn ⟨(t, y n t), ht, hy⟩
    simpa only [g, tc, cl, scalarClamp_eq_self _ _ _ ht,
      scalarClamp_eq_self _ _ _ hy, dist_comm] using h.le
  obtain ⟨z, hz0, hz⟩ := bounded_scalar_reference g L K hLip hcont hbound y
    (fun n t => f (pn n, t, y n t)) v c r hder hinput happ htube
  refine ⟨z, hz0, fun t ht => ⟨?_, (hz t ht).2⟩⟩
  have hzmem : z t ∈ Icc (c - R) (c + R) := by
    have hb := abs_le.mp (hz t ht).2
    constructor <;> linarith only [hb.1, hb.2, hrR]
  simpa only [g, tc, cl, scalarClamp_eq_self _ _ _ ht,
    scalarClamp_eq_self _ _ _ hzmem] using (hz t ht).1

end Hilbert16.RawPackets.AdditiveBActionNormalization
