import Mathlib.Topology.MetricSpace.Sequences
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripTrajectory
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Bounded analytic operations for the actual mixed endpoint strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

abbrev MixedStripPoint (S : MixedSpec) :=
  Space (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))

def mixedStripInitial (S : MixedSpec) (p : MixedFiniteParameters S) : MixedFiniteParameters S × ℝ :=
  (p,p.2.2.2.2.1-S.stateCenter)

theorem mixedStripInitial_analytic (S : MixedSpec) (p : MixedFiniteParameters S) :
    AnalyticAt ℝ (mixedStripInitial S) p :=
  analyticAt_id.prod ((analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd.comp analyticAt_snd)))).sub analyticAt_const)

def mixedStripOrdinaryInitial (S : MixedSpec) (x : MixedStripPoint S) : MixedFiniteParameters S × ℝ :=
  mixedStripInitial S (mixedEquiv S.left.count S.right.count S.ordinaryDimension x)

theorem mixedStripOrdinaryInitial_analytic (S : MixedSpec) (x : MixedStripPoint S) :
    AnalyticAt ℝ (mixedStripOrdinaryInitial S) x :=
  (mixedStripInitial_analytic S _).comp
    ((mixedEquiv S.left.count S.right.count S.ordinaryDimension).toContinuousLinearMap.analyticAt x)

def mixedStripOrdinaryArguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A : ℝ) (left : Bool) (x : Space a) :
    MixedStripPoint S :=
  (mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm (mixedStripParameters C N A left x)

/-- The finite independent mixed flow gives the actual original strip
endpoint throughout their common old independent-argument domain.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixedStripFlow_original_identity {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A : ℝ) (left : Bool) (hA : 0 < A)
    (U : Set (MixedFiniteParameters S × ℝ)) (Φ : (MixedFiniteParameters S × ℝ) × ℝ → ℝ)
    (initial : ∀ w ∈ U, Φ (w,0) = w.2)
    (solution : ∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
      (w.1,s,Φ (w,s)) ∈ mixedFiniteDomain S ∧
      HasDerivAt (fun t => Φ (w,t)) (mixedFiniteField S (w.1,s,Φ (w,s))) s)
    (x : Space a) (hx : x ∈ K.domain) (hcut : A ≤ N.clock (C.layout x).1)
    (hw : mixedStripInitial S (mixedStripParameters C N A left x) ∈ U) :
    Φ (mixedStripInitial S (mixedStripParameters C N A left x),1)+S.stateCenter =
      K.solution x (layerStripTime A left (N.clock (C.layout x).1)⁻¹ 1) := by
  have heq : EqOn (fun s => Φ (mixedStripInitial S (mixedStripParameters C N A left x),s))
      (fun s => K.solution x (layerStripTime A left (N.clock (C.layout x).1)⁻¹ s)-S.stateCenter)
      (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (mixedFiniteField_analytic S) (mixedStripParameters C N A left x))
    · exact HasDerivAt.continuousOn fun s hs => (solution _ hw s hs).2
    · exact fun s hs => (solution _ hw s hs).1
    · exact fun s hs => ((solution _ hw s (Ico_subset_Icc_self hs)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn (mixedStrip_original_derivative C N A left hA x hx hcut)
    · exact fun s hs => (mixedStrip_original_derivative C N A left hA x hx hcut s
        (Ico_subset_Icc_self hs)).hasDerivWithinAt
    · exact initial _ hw
  have h := heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  dsimp at h
  linarith

/-- One already fixed endpoint cut constructs its own bounded analytic
operation, centered at the actual selected finite argument limit. The
OLD working-state margin supplies the full limiting flow.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_large_clock_strip_operation {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (A : ℝ) (left : Bool) (hA : 0 < A)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ op : BoundedAnalyticOperation
      (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))),
      (mixedEquiv S.left.count S.right.count S.ordinaryDimension op.center).1 = A*(N.scale : ℝ) ∧
      (mixedEquiv S.left.count S.right.count S.ordinaryDimension op.center).2.1 = 0 ∧
      Tendsto (fun n => mixedStripOrdinaryArguments C N A left (sequence (σ n))) atTop (𝓝 op.center) ∧
      (∀ x ∈ K.domain, A ≤ N.clock (C.layout x).1 →
        mixedStripOrdinaryArguments C N A left x ∈ ball op.center op.radius →
        op.value (mixedStripOrdinaryArguments C N A left x) =
          K.solution x (layerStripTime A left (N.clock (C.layout x).1)⁻¹ 1)) ∧
      Tendsto (fun n => K.solution (sequence (σ n))
        (layerStripTime A left (N.clock (C.layout (sequence (σ n))).1)⁻¹ 1)) atTop (𝓝 (op.value op.center)) := by
  obtain ⟨σ,hσ,p,z,hL,hW,hparams,hz,hode,hstate,hconverges⟩ :=
    mixed_large_clock_strip_trajectory C N working A left hA sequence admitted large W finite
  obtain ⟨V,ε,Φ,hV,hp,hε,hΦ,hinitial,hsolution,_⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (mixedFiniteDomain_open S) (mixedFiniteField_analytic S)
      p z (fun t ht => (hode t ht).1) (fun t ht => (hode t ht).2)
  let point := (mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm p
  let U := mixedStripOrdinaryInitial S ⁻¹' V
  have hU : IsOpen U := hV.preimage
    (continuous_iff_continuousAt.mpr fun x => (mixedStripOrdinaryInitial_analytic S x).continuousAt)
  have hpoint : point ∈ U := by
    change mixedStripInitial S _ ∈ V
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simpa only [mixedStripInitial,hz] using hp
  have htime : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1+ε) := fun s hs =>
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let f : MixedStripPoint S → ℝ := fun x => Φ (mixedStripOrdinaryInitial S x,1)+S.stateCenter
  have hf : AnalyticOnNhd ℝ f U := by
    intro x hx
    exact (hΦ (mixedStripOrdinaryInitial S x,1) ⟨hx,htime (by norm_num)⟩).comp
      (f := fun y : MixedStripPoint S => (mixedStripOrdinaryInitial S y,(1 : ℝ)))
      ((mixedStripOrdinaryInitial_analytic S x).prod analyticAt_const) |>.add analyticAt_const
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU point hpoint
  let op : BoundedAnalyticOperation (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))) := {
    center := point
    radius := r/4
    radius_positive := div_pos hr (by norm_num)
    value := f
    analytic := hf.mono fun x hx => hball (Metric.ball_subset_ball (by linarith) hx) }
  have hlimit : Tendsto (fun n => mixedStripOrdinaryArguments C N A left (sequence (σ n)))
      atTop (𝓝 op.center) :=
    ((mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm.continuous.tendsto p).comp hparams
  have hidentity (x : Space a) (hx : x ∈ K.domain) (hcut : A ≤ N.clock (C.layout x).1)
      (hop : mixedStripOrdinaryArguments C N A left x ∈ ball op.center op.radius) :
      op.value (mixedStripOrdinaryArguments C N A left x) =
        K.solution x (layerStripTime A left (N.clock (C.layout x).1)⁻¹ 1) := by
    have hu : mixedStripOrdinaryArguments C N A left x ∈ U :=
      hball (Metric.ball_subset_ball (by dsimp [op] at hop ⊢; linarith) hop)
    have hi : mixedStripOrdinaryInitial S (mixedStripOrdinaryArguments C N A left x) =
        mixedStripInitial S (mixedStripParameters C N A left x) := by
      simp only [mixedStripOrdinaryInitial,mixedStripOrdinaryArguments,ContinuousLinearEquiv.apply_symm_apply]
    change Φ (mixedStripOrdinaryInitial S (mixedStripOrdinaryArguments C N A left x),1)+_ = _
    rw [hi]
    apply mixedStripFlow_original_identity C N A left hA V Φ hinitial
      (fun w hw t ht => hsolution w hw t (htime ht)) x hx hcut
    exact hi ▸ hu
  have heventual : (fun n => op.value (mixedStripOrdinaryArguments C N A left (sequence (σ n)))) =ᶠ[atTop]
      (fun n => K.solution (sequence (σ n))
        (layerStripTime A left (N.clock (C.layout (sequence (σ n))).1)⁻¹ 1)) := by
    filter_upwards [(N.clock_large _ (large.comp hσ.tendsto_atTop)).eventually (eventually_ge_atTop A),
      hlimit.eventually (ball_mem_nhds _ op.radius_positive)] with n hn hop
    exact hidentity _ (admitted _) hn hop
  refine ⟨σ,hσ,op,?_,?_,hlimit,hidentity,?_⟩
  · simpa only [op,point,ContinuousLinearEquiv.apply_symm_apply] using hL
  · simpa only [op,point,ContinuousLinearEquiv.apply_symm_apply] using hW
  · exact ((op.analytic _ (mem_ball_self (by linarith [op.radius_positive]))).continuousAt.tendsto.comp hlimit).congr' heventual

end Hilbert16.RawPackets
