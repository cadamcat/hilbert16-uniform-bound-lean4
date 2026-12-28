import Mathlib.Topology.MetricSpace.Sequences
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripTrajectory
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-! # Ordinary analytic operations for original layer endpoint strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

def layerStripInitial (S : LayerSpec) (p : LayerFiniteParameters S) :
    LayerFiniteParameters S × ℝ := (p, p.2.2.2.1 - S.base.stateCenter)

theorem layerStripInitial_analytic (S : LayerSpec) (p : LayerFiniteParameters S) :
    AnalyticAt ℝ (layerStripInitial S) p :=
  analyticAt_id.prod ((analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd)))).sub analyticAt_const)

def layerStripOrdinaryInitial (S : LayerSpec) (x : LayerPoint S) :
    LayerFiniteParameters S × ℝ :=
  layerStripInitial S (layerEquiv S.left.count S.right.count S.ordinaryDimension x)

theorem layerStripOrdinaryInitial_analytic (S : LayerSpec) (x : LayerPoint S) :
    AnalyticAt ℝ (layerStripOrdinaryInitial S) x :=
  (layerStripInitial_analytic S _).comp
    ((layerEquiv S.left.count S.right.count S.ordinaryDimension).toContinuousLinearMap.analyticAt x)

def layerStripOrdinaryArguments {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (left : Bool) (x : Space a) : LayerPoint S :=
  (layerEquiv S.left.count S.right.count S.ordinaryDimension).symm
    (layerStripOriginalParameters C A left x)

/-- The ordinary independent strip flow agrees with the actual original
endpoint whenever its independent initial arguments agree. The identity
holds throughout the common old-argument neighborhood.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem layerStripFlow_original_identity {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (left : Bool) (hA : 0 < A)
    (U : Set (LayerFiniteParameters S × ℝ))
    (Φ : (LayerFiniteParameters S × ℝ) × ℝ → ℝ)
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
      (w.1, s, Φ (w, s)) ∈ layerStripDomain S A left ∧
      HasDerivAt (fun t => Φ (w, t)) (layerStripField S A left (w.1, s, Φ (w, s))) s)
    (x : Space a) (hx : x ∈ K.domain) (hAq : A ≤ (C.layout x).1)
    (hw : layerStripInitial S (layerStripOriginalParameters C A left x) ∈ U) :
    Φ (layerStripInitial S (layerStripOriginalParameters C A left x), 1) + S.base.stateCenter =
      K.solution x (layerStripTime A left (C.layout x).1⁻¹ 1) := by
  have heq : EqOn (fun s => Φ (layerStripInitial S (layerStripOriginalParameters C A left x), s))
      (fun s => K.solution x (layerStripTime A left (C.layout x).1⁻¹ s) - S.base.stateCenter)
      (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (layerStripField_analytic S A left)
        (layerStripOriginalParameters C A left x))
    · exact HasDerivAt.continuousOn fun s hs => (solution _ hw s hs).2
    · intro s hs
      exact (solution _ hw s hs).1
    · intro s hs
      exact ((solution _ hw s (Ico_subset_Icc_self hs)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn (layerStrip_original_derivative C A left hA x hx hAq)
    · intro s hs
      exact (layerStrip_original_derivative C A left hA x hx hAq s (Ico_subset_Icc_self hs)).hasDerivWithinAt
    · exact initial _ hw
  have h := heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  dsimp at h
  linarith

/-- A fixed endpoint strip produces a bounded analytic operation from
the original admitted large-clock sequence and working room alone. The
inverse clock, reanchored amplitudes, input state and ordinary parameters
are independent arguments of this operation, with strict room at their
selected limit. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778. -/
theorem layer_large_clock_strip_operation {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (A : ℝ) (left : Bool) (hA : 0 < A)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ op : BoundedAnalyticOperation (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))),
        (layerEquiv S.left.count S.right.count S.ordinaryDimension op.center).1 = 0 ∧
        Tendsto (fun n => layerStripOrdinaryArguments C A left (sequence (σ n))) atTop (𝓝 op.center) ∧
        (∀ x ∈ K.domain, A ≤ (C.layout x).1 →
          layerStripOrdinaryArguments C A left x ∈ ball op.center op.radius →
          op.value (layerStripOrdinaryArguments C A left x) =
            K.solution x (layerStripTime A left (C.layout x).1⁻¹ 1)) ∧
        Tendsto (fun n => K.solution (sequence (σ n))
          (layerStripTime A left (C.layout (sequence (σ n))).1⁻¹ 1)) atTop (𝓝 (op.value op.center)) := by
  obtain ⟨σ, hσ, p, z, hδ, hparams, hz, hode, hstate, hconverges⟩ :=
    layer_large_clock_strip_trajectory C working A left hA sequence admitted large
  obtain ⟨V, ε, Φ, hV, hp, hε, hΦ, hinitial, hsolution, _⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (layerStripDomain_open S A left)
      (layerStripField_analytic S A left) p z
      (fun t ht => (hode t ht).1) (fun t ht => (hode t ht).2)
  let point := (layerEquiv S.left.count S.right.count S.ordinaryDimension).symm p
  let U := layerStripOrdinaryInitial S ⁻¹' V
  have hU : IsOpen U := hV.preimage
    (continuous_iff_continuousAt.mpr fun x => (layerStripOrdinaryInitial_analytic S x).continuousAt)
  have hpoint : point ∈ U := by
    change layerStripInitial S _ ∈ V
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simpa only [layerStripInitial, hz] using hp
  have htime : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let f : LayerPoint S → ℝ := fun x => Φ (layerStripOrdinaryInitial S x, 1) + S.base.stateCenter
  have hf : AnalyticOnNhd ℝ f U := by
    intro x hx
    exact (hΦ (layerStripOrdinaryInitial S x, 1) ⟨hx, htime (by norm_num)⟩).comp
      (f := fun y : LayerPoint S => (layerStripOrdinaryInitial S y, (1 : ℝ)))
      ((layerStripOrdinaryInitial_analytic S x).prod analyticAt_const) |>.add analyticAt_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU point hpoint
  let op : BoundedAnalyticOperation (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))) := {
    center := point
    radius := r / 4
    radius_positive := div_pos hr (by norm_num)
    value := f
    analytic := hf.mono fun x hx => hball (Metric.ball_subset_ball (by linarith) hx) }
  have hlimit : Tendsto (fun n => layerStripOrdinaryArguments C A left (sequence (σ n)))
      atTop (𝓝 op.center) :=
    ((layerEquiv S.left.count S.right.count S.ordinaryDimension).symm.continuous.tendsto p).comp hparams
  have hidentity (x : Space a) (hx : x ∈ K.domain) (hAq : A ≤ (C.layout x).1)
      (hop : layerStripOrdinaryArguments C A left x ∈ ball op.center op.radius) :
      op.value (layerStripOrdinaryArguments C A left x) =
        K.solution x (layerStripTime A left (C.layout x).1⁻¹ 1) := by
    have hu : layerStripOrdinaryArguments C A left x ∈ U :=
      hball (Metric.ball_subset_ball (by dsimp [op] at hop ⊢; linarith) hop)
    have hi : layerStripOrdinaryInitial S (layerStripOrdinaryArguments C A left x) =
        layerStripInitial S (layerStripOriginalParameters C A left x) := by
      simp only [layerStripOrdinaryInitial, layerStripOrdinaryArguments, ContinuousLinearEquiv.apply_symm_apply]
    change Φ (layerStripOrdinaryInitial S (layerStripOrdinaryArguments C A left x), 1) + _ = _
    rw [hi]
    apply layerStripFlow_original_identity C A left hA V Φ hinitial
      (fun w hw t ht => hsolution w hw t (htime ht)) x hx hAq
    exact hi ▸ hu
  have heventual : (fun n => op.value (layerStripOrdinaryArguments C A left (sequence (σ n)))) =ᶠ[atTop]
      (fun n => K.solution (sequence (σ n))
        (layerStripTime A left (C.layout (sequence (σ n))).1⁻¹ 1)) := by
    filter_upwards [(large.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop A),
      hlimit.eventually (ball_mem_nhds _ op.radius_positive)] with n hn hop
    exact hidentity _ (admitted _) hn hop
  refine ⟨σ, hσ, op, ?_, hlimit, hidentity, ?_⟩
  · simpa only [op, point, ContinuousLinearEquiv.apply_symm_apply] using hδ
  · exact ((op.analytic _ (mem_ball_self (by linarith [op.radius_positive]))).continuousAt.tendsto.comp hlimit).congr' heventual

end Hilbert16.RawPackets
