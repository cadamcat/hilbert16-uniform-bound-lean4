import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CompactReference
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointIdentity
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
/-! # Ordinary operations on actual fixed endpoint strips

Original trajectories in their retained state tube construct the limiting
reference flow and a bounded analytic endpoint operation internally.
Source: 10-terminal.tex:530–555,890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli
open scoped Topology

/-- A fixed strip of the original finite-ratio family has an ordinary
analytic endpoint operation on all its independent arguments. The reference
solution, analytic room and operation are constructed from the original
working room, with no additional flow or extension premise. -/
theorem endpoint_strip_operation {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) (T : ℝ) (hT : 0 ≤ T)
    (hfit : ∀ n, s n + T ≤ additiveBActionLength C (x n)) :
    ∃ (σ : ℕ → ℕ) (op : BoundedAnalyticOperation (segmentCount S)),
      StrictMono σ ∧
      Tendsto (fun n => segmentPoint C (x (σ n)) 0 (s (σ n)) T) atTop (𝓝 op.center) ∧
      ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
        segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
        op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T) := by
  obtain ⟨σ, p, r, hσ, hr, hrS, hp, hroom, htube⟩ :=
    endpoint_strip_subsequence C workingRoom x hx hq s hs T hT hfit
  let pn := fun n => segmentPoint C (x (σ n)) 0 (s (σ n)) T
  let y := fun n t => additiveBActionState C (x (σ n)) (s (σ n) + T * t)
  let v := layerInput S.left.count S.right.count (parameterCount S) p
  have hinput : Tendsto (fun n => y n 0) atTop (𝓝 v) := by
    have h := ((layerInput_cont S.left.count S.right.count (parameterCount S)).tendsto p).comp hp
    apply h.congr'
    apply Eventually.of_forall
    intro n
    change (layerEquiv _ _ _ (segmentPoint C (x (σ n)) 0 (s (σ n)) T)).2.2.2.1 = y n 0
    simp only [segmentPoint_layout, segmentLayout, y, sub_zero, mul_zero, add_zero]
  have hwide : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ z ∈ Icc (S.stateCenter - (r + S.stateRadius) / 2)
        (S.stateCenter + (r + S.stateRadius) / 2), (p, t, z) ∈ endpointDomain S := by
    intro t ht z hz
    apply hroom t ht z
    apply abs_lt.mpr
    constructor <;> linarith only [hz.1, hz.2, hrS]
  obtain ⟨z, hz0, hz⟩ := compact_scalar_reference (endpointDomain S) (endpointField S)
    (endpointDomain_open S) (endpointField_analytic S) p pn hp y v S.stateCenter r
    ((r + S.stateRadius) / 2) hr.le (by linarith only [hrS]) hwide
    (fun n t ht => endpoint_working_derivative C workingRoom (hx _) (hs _) hT (hfit _) ht)
    hinput (Eventually.of_forall htube)
  obtain ⟨U, ε, Φ, hU, hpU, hε, hΦ, hinit, hode, _href⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (endpointDomain_open S)
      (endpointField_analytic S) p z
      (fun t ht => hroom t ht (z t) ((hz t ht).2.trans_lt hrS))
      (fun t ht => (hz t ht).1)
  let domain := endpointParameters S ⁻¹' U
  have hd : IsOpen domain := hU.preimage
    (continuous_iff_continuousAt.mpr fun q => (endpointParameters_analytic S q).continuousAt)
  have hpd : p ∈ domain := by
    change (p, v) ∈ U
    simpa only [hz0] using hpU
  let f := fun q => Φ (endpointParameters S q, (1 : ℝ))
  have hf : AnalyticOnNhd ℝ f domain := by
    intro q hq
    have hqU : endpointParameters S q ∈ U := hq
    exact (hΦ (endpointParameters S q, 1) ⟨hqU, by constructor <;> linarith only [hε]⟩).comp
      (f := fun q => (endpointParameters S q, (1 : ℝ)))
      ((endpointParameters_analytic S q).prod analyticAt_const)
  obtain ⟨d, hdpos, hball⟩ := Metric.isOpen_iff.mp hd p hpd
  let op : BoundedAnalyticOperation (segmentCount S) := {
    center := p
    radius := d / 4
    radius_positive := div_pos hdpos (by norm_num)
    value := f
    analytic := hf.mono fun q hq => hball (Metric.ball_subset_ball (by linarith) hq) }
  refine ⟨σ, op, hσ, hp, ?_⟩
  intro q hq u hu hfitq harg
  have hqU : endpointParameters S (segmentPoint C q 0 u T) ∈ U :=
    hball (Metric.ball_subset_ball (by dsimp [op] at harg ⊢; linarith only [hdpos]) harg)
  apply endpoint_flow_original_identity C workingRoom U Φ hinit
    (fun w hw t ht => hode w hw t ⟨by linarith only [hε, ht.1], by linarith only [hε, ht.2]⟩)
    q hq u T hu hT hfitq hqU

end Hilbert16.RawPackets.AdditiveBActionNormalization
