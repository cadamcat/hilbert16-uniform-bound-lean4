import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.Flows.LocalAnalyticFlow
/-! # Joint analytic dependence of a scalar kernel at interior times -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The actual chosen solution is jointly analytic for admitted independent
arguments and interior times. The equality follows from analytic ODE
uniqueness, so no behavior outside the closed time interval is assumed.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem kernel_interior_solution_analytic {a : ℕ} (K : ScalarKernel a) :
    AnalyticOnNhd ℝ (fun w : Space a × ℝ => K.solution w.1 w.2)
      (K.domain ×ˢ Ioo (0 : ℝ) 1) := by
  rintro ⟨x, s⟩ ⟨hx, hs⟩
  obtain ⟨U, ε, Φ, hU, hxU, hε, hΦ, hinitial, hsolution, _⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along K.stateDomain_open K.field_analytic x
      (K.solution x) (K.solution_room x hx) (K.solution_derivative x hx)
  rw [K.solution_initial x hx] at hxU
  have htime : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmatch (y : Space a) (hy : y ∈ K.domain) (hyU : (y, K.input y) ∈ U) :
      EqOn (fun t => Φ ((y, K.input y), t)) (K.solution y) (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice K.field_analytic y)
    · exact HasDerivAt.continuousOn fun t ht => (hsolution _ hyU t (htime ht)).2
    · exact fun t ht => (hsolution _ hyU t (htime ht)).1
    · exact fun t ht => ((hsolution _ hyU t (htime (Ico_subset_Icc_self ht))).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn (K.solution_derivative y hy)
    · exact fun t ht => (K.solution_derivative y hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · rw [hinitial _ hyU, K.solution_initial y hy]
  have hargs : AnalyticAt ℝ (fun w : Space a × ℝ => ((w.1, K.input w.1), w.2)) (x, s) :=
    (analyticAt_fst.prod ((K.input_analytic x hx).comp analyticAt_fst)).prod analyticAt_snd
  have hana : AnalyticAt ℝ (fun w : Space a × ℝ => Φ ((w.1, K.input w.1), w.2)) (x, s) :=
    (hΦ _ ⟨hxU, htime (Ioo_subset_Icc_self hs)⟩).comp hargs
  have heq : (fun w : Space a × ℝ => Φ ((w.1, K.input w.1), w.2)) =ᶠ[𝓝 (x, s)]
      (fun w => K.solution w.1 w.2) := by
    have hi : ContinuousAt (fun w : Space a × ℝ => (w.1, K.input w.1)) (x, s) :=
      (analyticAt_fst.prod ((K.input_analytic x hx).comp analyticAt_fst)).continuousAt
    filter_upwards [hi.eventually (hU.mem_nhds hxU),
      (K.domain_open.prod isOpen_Ioo).mem_nhds (show (x, s) ∈ K.domain ×ˢ Ioo (0 : ℝ) 1 from ⟨hx, hs⟩)]
      with w hw hdom
    exact hmatch w.1 hdom.1 hw (Ioo_subset_Icc_self hdom.2)
  exact hana.congr heq

end Hilbert16.RawPackets
