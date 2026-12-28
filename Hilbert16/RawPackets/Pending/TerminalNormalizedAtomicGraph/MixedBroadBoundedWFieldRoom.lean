import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
/-! # Bounded-clock field rooms for broad working-state limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

/-- The limiting coefficient box can be recentered at any specified
state in the original analytic disk, including a previously constructed
interior state center. Source: 10-terminal.tex:973–1029. -/
theorem mixed_bounded_W_field_room_from_box
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (rates : MixedBoundedWRateData S) (limit : Space a) (W : ℝ) (hW : 0 ≤ W)
    (β : ℝ) (box : C.layout limit ∈ mixedFiniteParameterBox S 0 0 C.amplitude β C.parameterSlack)
    (v : ℝ) (hv : |v-S.stateCenter| < S.stateRadius) :
    Nonempty (MixedBoundedWFieldRoom S v (mixedBoundedWParameter S W (C.layout limit).2.2.1
      (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)) := by
  apply mixed_bounded_W_field_room_exists S rates v W hW _ _ _ _ _ _ hv
  · apply lt_of_le_of_lt _ C.amplitude_small
    simpa only [mem_closedBall,dist_zero_right] using box.1.2.2.1
  · apply lt_of_le_of_lt _ C.amplitude_small
    simpa only [mem_closedBall,dist_zero_right] using box.1.2.2.2.1
  · apply lt_of_le_of_lt _ C.parameterSlack_small
    simpa only [mem_closedBall,dist_eq_norm] using box.1.2.2.2.2.2

/-- A selected nonclock limit with a retained working-state bound
constructs the same independent bounded-clock field room. Admission to
the old kernel is unnecessary for this construction.
Source: 10-terminal.tex:846–889,973–1029,1085–1105. -/
theorem mixed_broad_bounded_W_field_room
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (rates : MixedBoundedWRateData S) (sequence : ℕ → Space a) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit)) (W : ℝ) (hW : 0 ≤ W)
    (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W))
    (β : ℝ) (hβ : β < S.stateRadius)
    (box : C.layout limit ∈ mixedFiniteParameterBox S 0 0 C.amplitude β C.parameterSlack) :
    Tendsto (fun n => mixedBoundedWParameters C (sequence n)) atTop
      (𝓝 (mixedBoundedWParameter S W (C.layout limit).2.2.1
        (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)) ∧
    Tendsto (fun n => (C.layout (sequence n)).2.2.2.2.1) atTop
      (𝓝 (C.layout limit).2.2.2.2.1) ∧
    Nonempty (MixedBoundedWFieldRoom S (C.layout limit).2.2.2.2.1
      (mixedBoundedWParameter S W (C.layout limit).2.2.1
        (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)) := by
  have htuple : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 (C.layout limit).2.2) := by
    simpa only [Function.comp_def,PrimitiveCertificate.withoutClocks,ContinuousLinearEquiv.apply_symm_apply]
      using (C.layout.continuous.snd.snd.tendsto limit).comp converges
  have he := htuple.fst_nhds
  have hd := htuple.snd_nhds.fst_nhds
  have hz := htuple.snd_nhds.snd_nhds.fst_nhds
  have hη := htuple.snd_nhds.snd_nhds.snd_nhds
  have hl : ‖(C.layout limit).2.2.1‖ < S.profileRadius :=
    lt_of_le_of_lt (by simpa only [mem_closedBall,dist_zero_right] using box.1.2.2.1) C.amplitude_small
  have hr : ‖(C.layout limit).2.2.2.1‖ < S.profileRadius :=
    lt_of_le_of_lt (by simpa only [mem_closedBall,dist_zero_right] using box.1.2.2.2.1) C.amplitude_small
  have hpar : ‖(C.layout limit).2.2.2.2.2-S.parameterCenter‖ < S.parameterRadius :=
    lt_of_le_of_lt (by simpa only [mem_closedBall,dist_eq_norm] using box.1.2.2.2.2.2) C.parameterSlack_small
  have hv : |(C.layout limit).2.2.2.2.1-S.stateCenter| < S.stateRadius :=
    lt_of_le_of_lt (by simpa only [mem_closedBall,Real.dist_eq] using box.1.2.2.2.2.1) hβ
  refine ⟨?_,hz,mixed_bounded_W_field_room_exists S rates _ W hW _ _ _ hl hr hpar hv⟩
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_left] using finite
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_left,Fin.append_right]
          using tendsto_pi_nhds.mp he j
      · simpa only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_left,Fin.append_right]
          using tendsto_pi_nhds.mp hd j
    · simpa only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_right]
        using tendsto_pi_nhds.mp hη j

end Hilbert16.RawPackets
