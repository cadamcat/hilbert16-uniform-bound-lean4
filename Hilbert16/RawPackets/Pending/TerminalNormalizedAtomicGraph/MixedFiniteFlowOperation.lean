import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteExtendedTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
/-! # Ordinary analytic operations on broad mixed flow neighborhoods -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

/-- The independent finite mixed equation is solved throughout the
operation's doubled analytic ball. Admission to the old kernel is not
required for these local solutions. -/
structure MixedFiniteFlowOperation {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) where
  operation : BoundedAnalyticOperation a
  solves : ∀ x ∈ ball operation.center (2*operation.radius),
    ∃ z : ℝ → ℝ, z 0 = (C.layout x).2.2.2.2.1-S.stateCenter ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt z (mixedFiniteField S (C.layout x,t,z t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (C.layout x,t,z t) ∈ mixedFiniteDomain S) ∧
      operation.value x = z 1+S.stateCenter

/-- An actual finite reference trajectory constructs a fixed ordinary
operation centered at its full independent argument tuple. The whole
doubled ball retains the broad analytic field room.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:772–789. -/
theorem mixed_finite_flow_operation_of_trajectory {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x₀ : Space a) (z : ℝ → ℝ)
    (initial : z 0 = (C.layout x₀).2.2.2.2.1-S.stateCenter)
    (derivative : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt z (mixedFiniteField S (C.layout x₀,t,z t)) t)
    (room : ∀ t ∈ Icc (0 : ℝ) 1, (C.layout x₀,t,z t) ∈ mixedFiniteDomain S) :
    ∃ F : MixedFiniteFlowOperation C, F.operation.center = x₀ := by
  obtain ⟨V,δ,Φ,hV,hV₀,hδ,hΦ,hinit,hode,_⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (mixedFiniteDomain_open S)
      (mixedFiniteField_analytic S) (C.layout x₀) z room derivative
  have htime : Icc (0 : ℝ) 1 ⊆ Ioo (-δ) (1+δ) := fun t ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let U := mixedFiniteInitial C ⁻¹' V
  have hopen : IsOpen U := hV.preimage
    (continuous_iff_continuousAt.mpr fun x => (mixedFiniteInitial_analytic C x).continuousAt)
  have hx₀ : x₀ ∈ U := by
    change (C.layout x₀,(C.layout x₀).2.2.2.2.1-S.stateCenter) ∈ V
    simpa only [initial] using hV₀
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  have hsub : ball x₀ (2*(ε/3)) ⊆ U := fun x hx =>
    hball (ball_subset_ball (by linarith : 2*(ε/3) ≤ ε) hx)
  let f := fun x => Φ (mixedFiniteInitial C x,1)+S.stateCenter
  have hf : AnalyticOnNhd ℝ f U := by
    intro x hx
    exact (hΦ (mixedFiniteInitial C x,1) ⟨hx,htime (by norm_num)⟩).comp
      (f := fun y : Space a => (mixedFiniteInitial C y,(1 : ℝ)))
      ((mixedFiniteInitial_analytic C x).prod analyticAt_const) |>.add analyticAt_const
  let op : BoundedAnalyticOperation a := ⟨x₀,ε/3,by positivity,f,hf.mono hsub⟩
  refine ⟨⟨op,?_⟩,rfl⟩
  intro x hx
  have hw := hsub hx
  exact ⟨fun t => Φ (mixedFiniteInitial C x,t),hinit _ hw,
    fun t ht => (hode _ hw t (htime ht)).2,
    fun t ht => (hode _ hw t (htime ht)).1,rfl⟩

/-- Compact working trajectories supply the reference flow operation
even when their initial states lie outside the old admitted input box.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem mixed_finite_extended_flow_operation {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (M N α β σ r : ℝ)
    (hα : α < S.profileRadius) (hσ : σ < S.parameterRadius)
    (hr : 0 ≤ r) (hrS : r < S.stateRadius)
    (sequence : ℕ → Space a) (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit))
    (inside : ∀ n, C.layout (sequence n) ∈ mixedFiniteParameterBox S M N α β σ)
    (z : ℕ → ℝ → ℝ) (initial : ∀ n, z n 0 = (C.layout (sequence n)).2.2.2.2.1-S.stateCenter)
    (derivative : ∀ n t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (z n) (mixedFiniteField S (C.layout (sequence n),t,z n t)) t)
    (state : ∀ n t, t ∈ Icc (0 : ℝ) 1 → |z n t| ≤ r) :
    ∃ F : MixedFiniteFlowOperation C, F.operation.center = limit := by
  obtain ⟨z₀,hz₀,hd₀,hr₀⟩ := mixed_finite_extended_trajectory M N α β σ r hα hσ hr hrS
    (fun n => C.layout (sequence n)) (C.layout limit) inside
    ((C.layout.continuous.tendsto limit).comp converges) z initial derivative state
  exact mixed_finite_flow_operation_of_trajectory C limit z₀ hz₀ hd₀ hr₀

end Hilbert16.RawPackets
