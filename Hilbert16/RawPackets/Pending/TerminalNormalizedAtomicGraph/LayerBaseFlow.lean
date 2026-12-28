import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticFlowInverse
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
/-! # A regular analytic base flow about an actual limiting trajectory -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

def layerBaseDomain (S : LayerSpec) : Set (LayerBasePoint S) :=
  layerBasePoint S ⁻¹' layerMiddleDomain S

theorem layerBaseDomain_open (S : LayerSpec) : IsOpen (layerBaseDomain S) :=
  (layerMiddleDomain_open S).preimage
    (continuous_iff_continuousAt.mpr fun w => (layerBasePoint_analytic S w).continuousAt)

theorem layerBaseField_analytic (S : LayerSpec) :
    AnalyticOnNhd ℝ (layerBaseField S) (layerBaseDomain S) := fun w hw =>
  (layerMiddleField_analytic S _ hw).comp (f := layerBasePoint S) (layerBasePoint_analytic S w)

/-- The actual unforced reference constructs a jointly analytic base flow
with independent time shift and ordinary parameters. Its initial-state
derivative never vanishes, and one common neighborhood retains the state
margin throughout the closed slow interval. The original small input disk
need not contain the new reference input.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layer_base_regular_flow (S : LayerSpec) (η : Space S.ordinaryDimension)
    (hη : ‖η - S.base.parameterCenter‖ < S.base.parameterRadius)
    (r : ℝ) (hrS : r < S.base.stateBound) (b : ℝ → ℝ)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt b
      (S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => s)
        (fun _ : Fin 1 => b s + S.base.stateCenter)) η)) s)
    (hbs : ∀ s ∈ Icc (0 : ℝ) 1, |b s| ≤ r) :
    ∃ (U : Set (LayerBaseParameters S × ℝ)) (ε : ℝ)
      (Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ),
      IsOpen U ∧ ((η, 0), b 0) ∈ U ∧ 0 < ε ∧
      AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)) ∧
      (∀ w ∈ U, Φ (w, 0) = w.2) ∧
      (∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
        (w.1, s, Φ (w, s)) ∈ layerBaseDomain S ∧
        HasDerivAt (fun t => Φ (w, t)) (layerBaseField S (w.1, s, Φ (w, s))) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Φ (((η, 0), b 0), s) = b s) ∧
      (∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, |Φ (w, s)| < S.base.stateBound) ∧
      ∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
        deriv (fun y : ℝ => Φ ((w.1, y), s)) w.2 ≠ 0 := by
  let p : LayerBaseParameters S := (η, 0)
  have hroom (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (p, s, b s) ∈ layerBaseDomain S :=
    layerMiddleDomain_mem S (0, 0, 0, S.base.stateCenter, η) 0 s (b s)
      (by norm_num) (by norm_num) hs
      (by simpa using S.profileRadius_positive) (by simpa using S.profileRadius_positive)
      ((hbs s hs).trans_lt hrS) hη
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt b
      (layerBaseField S (p, s, b s)) s := by
    simpa only [p, layerBaseField_formula, layerMiddleTime, mul_zero, zero_mul,
      sub_zero, zero_add, one_mul] using! hbd s hs
  obtain ⟨U, ε, Φ, hU, hU₀, hε, hΦ, hinit, hode, hmatch⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (layerBaseDomain_open S)
      (layerBaseField_analytic S) p b hroom hd
  have htime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s ∈ Ioo (-ε) (1 + ε) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hnear : ∀ᶠ w in 𝓝 (p, b 0), ∀ s ∈ Icc (0 : ℝ) 1,
      |Φ (w, s)| < S.base.stateBound := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hlt : |Φ ((p, b 0), s)| < S.base.stateBound := by
      rw [hmatch s hs]
      exact (hbs s hs).trans_lt hrS
    exact (hΦ ((p, b 0), s) ⟨hU₀, htime s hs⟩).continuousAt.abs.eventually
      (Iio_mem_nhds hlt)
  obtain ⟨V, hV, hVo, hV₀⟩ := _root_.mem_nhds_iff.mp hnear
  refine ⟨U ∩ V, ε, Φ, hU.inter hVo, ⟨hU₀, hV₀⟩, hε,
    hΦ.mono (prod_mono inter_subset_left le_rfl), ?_, ?_, hmatch, ?_, ?_⟩
  · intro w hw
    exact hinit w hw.1
  · intro w hw s hs
    exact hode w hw.1 s (htime s hs)
  · intro w hw s hs
    exact hV hw.2 s hs
  · intro w hw s hs
    exact analytic_scalar_flow_derivative_ne_zero (layerBaseDomain_open S)
      (layerBaseField_analytic S) hU hε hΦ hinit
      (fun w hw t ht => hode w hw t (htime t ht)) w hw.1 s hs

end Hilbert16.RawPackets
