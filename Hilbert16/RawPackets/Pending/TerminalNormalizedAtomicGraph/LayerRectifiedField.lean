import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ComplexRealDirection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
/-! # The independent rectified layer field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.ComplexExtension
open scoped Topology

def layerRectifiedPartial (S : LayerSpec) (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ)
    (x : LayerRectifiedArgs S ℂ) : ℂ :=
  fderiv ℂ V (layerRectifiedFlowPoint S x) (realIntoComplex (layerBaseFlowStateDirection S))

def layerRectifiedDomain (S : LayerSpec) (W : Set (ComplexSpace (S.ordinaryDimension + 3)))
    (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ) : Set (LayerRectifiedArgs S ℂ) :=
  {x | layerRectifiedFlowPoint S x ∈ W ∧ layerRectifiedArgument S V x ∈ S.field.domain}

def layerRectifiedValue (S : LayerSpec) (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ)
    (x : LayerRectifiedArgs S ℂ) : ℂ :=
  (layerRectifiedPartial S V x)⁻¹ * S.field.value (layerRectifiedArgument S V x)

theorem layerRectifiedDomain_open (S : LayerSpec)
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))} (hW : IsOpen W)
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (hV : AnalyticOnNhd ℂ V W) :
    IsOpen (layerRectifiedDomain S W V) := by
  have ho : IsOpen (layerRectifiedFlowPoint S ⁻¹' W) := hW.preimage
    (continuous_iff_continuousAt.mpr fun x => (layerRectifiedFlowPoint_analytic S x).continuousAt)
  have ha : AnalyticOnNhd ℂ (layerRectifiedArgument S V) (layerRectifiedFlowPoint S ⁻¹' W) :=
    fun x hx => layerRectifiedArgument_analytic S (hV _ hx)
  exact ha.continuousOn.isOpen_inter_preimage ho S.field.domain_open

/-- Rectification divides by the actual input derivative of the base flow.
All time, state, shift, amplitude and ordinary arguments remain independent.
Source: 07-regular.tex:68–81; 10-terminal.tex:846–889. -/
theorem layerRectifiedValue_analytic (S : LayerSpec)
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (hV : AnalyticOnNhd ℂ V W)
    (hregular : ∀ x ∈ W, fderiv ℂ V x (realIntoComplex (layerBaseFlowStateDirection S)) ≠ 0) :
    AnalyticOnNhd ℂ (layerRectifiedValue S V) (layerRectifiedDomain S W V) := by
  intro x hx
  let L : (ComplexSpace (S.ordinaryDimension + 3) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (realIntoComplex (layerBaseFlowStateDirection S))
  have he : AnalyticAt ℂ (fun z => fderiv ℂ V z (realIntoComplex (layerBaseFlowStateDirection S)))
      (layerRectifiedFlowPoint S x) :=
    (L.analyticAt _).comp (hV.fderiv _ hx.1)
  have hd : AnalyticAt ℂ (layerRectifiedPartial S V) x :=
    he.comp (f := layerRectifiedFlowPoint S) (layerRectifiedFlowPoint_analytic S x)
  exact (hd.inv (hregular _ hx.1)).mul
    ((S.field.analytic _ hx.2).comp (layerRectifiedArgument_analytic S (hV _ hx.1)))

/-- The structural zero-layer identity holds everywhere, including away
from any physical time-shift or clock tie.
Source: 07-regular.tex:68–81; 10-terminal.tex:846–889. -/
theorem layerRectifiedValue_zero (S : LayerSpec)
    (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ) (t y : ℂ)
    (α : ComplexSpace (S.ordinaryDimension + 1)) :
    layerRectifiedValue S V (layerRectifiedPack S t y 0 0 α) = 0 := by
  unfold layerRectifiedValue
  rw [layerRectifiedArgument_zero, S.zero_layers, mul_zero]

theorem layerRectifiedValue_real (S : LayerSpec)
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))} (hW : IsOpen W)
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (hV : AnalyticOnNhd ℂ V W)
    (hreal : ∀ x : Space (S.ordinaryDimension + 3), complexify x ∈ W →
      (V (complexify x)).im = 0)
    (x : LayerRectifiedArgs S ℝ) (hx : complexify x ∈ layerRectifiedDomain S W V) :
    (layerRectifiedValue S V (complexify x)).im = 0 := by
  have hflow : complexify (layerRectifiedFlowPoint S x) ∈ W := by
    rw [← layerRectifiedFlowPoint_real]
    exact hx.1
  have hVi : (V (layerRectifiedFlowPoint S (complexify x))).im = 0 := by
    rw [layerRectifiedFlowPoint_real]
    exact hreal _ hflow
  have hVr : V (layerRectifiedFlowPoint S (complexify x)) =
      ((V (layerRectifiedFlowPoint S (complexify x))).re : ℂ) :=
    Complex.ext rfl (by simpa using hVi)
  have hDi : (layerRectifiedPartial S V (complexify x)).im = 0 := by
    unfold layerRectifiedPartial
    rw [layerRectifiedFlowPoint_real]
    exact holomorphic_real_direction hW hV hreal (layerRectifiedFlowPoint S x)
      (layerBaseFlowStateDirection S) hflow
  let r : Space (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => layerRectifiedOldTime S x)
      (layerRectifiedLeft S x)) (layerRectifiedRight S x))
      (fun _ : Fin 1 => (V (layerRectifiedFlowPoint S (complexify x))).re + S.base.stateCenter))
      (fun j => layerRectifiedOrdinary S x j.succ)
  have harg : layerRectifiedArgument S V (complexify x) = complexify r := by
    unfold layerRectifiedArgument
    rw [hVr]
    ext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · simp [r, complexify, layerRectifiedOldTime, layerRectifiedTime, layerRectifiedOrdinary]
          · simp [r, complexify, layerRectifiedLeft]
        · simp [r, complexify, layerRectifiedRight]
      · simp only [Fin.append_left, Fin.append_right, r, complexify, Complex.ofReal_add]
    · simp [r, complexify, layerRectifiedOrdinary]
  have hFi : (S.field.value (layerRectifiedArgument S V (complexify x))).im = 0 := by
    rw [harg]
    have hm : complexify r ∈ S.field.domain := by rw [← harg]; exact hx.2
    exact S.field.real_values r hm
  simp only [layerRectifiedValue, Complex.mul_im, Complex.inv_im, hDi, hFi,
    neg_zero, zero_div, mul_zero, zero_mul, add_zero]

end Hilbert16.RawPackets
