import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ComplexRealDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
/-! # Differentiating the actual base-flow reconstruction -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.ComplexExtension
open scoped Topology

def layerBaseFlowTimeDirection (S : LayerSpec) : Space (S.ordinaryDimension + 3) :=
  Fin.cons 1 (Fin.cons 0 (Fin.cons 0 0))

theorem layer_base_coordinate_path_derivative (S : LayerSpec) (η : Space S.ordinaryDimension)
    (δ : ℝ) {y : ℝ → ℝ} {y' s : ℝ} (hy : HasDerivAt y y' s) :
    HasDerivAt (fun t : ℝ => (Fin.cons t (Fin.cons (y t) (Fin.cons δ η)) : Space (S.ordinaryDimension + 3)))
      (layerBaseFlowTimeDirection S + y' • layerBaseFlowStateDirection S) s := by
  let x : Space (S.ordinaryDimension + 3) := Fin.cons s (Fin.cons (y s) (Fin.cons δ η))
  have hd := ((hasDerivAt_const s x).add
    (((hasDerivAt_id s).sub_const s).smul_const (layerBaseFlowTimeDirection S))).add
      ((hy.sub_const (y s)).smul_const (layerBaseFlowStateDirection S))
  have heq : (fun t => x + (t - s) • layerBaseFlowTimeDirection S +
      (y t - y s) • layerBaseFlowStateDirection S) =
      (fun t : ℝ => (Fin.cons t (Fin.cons (y t) (Fin.cons δ η)) : Space (S.ordinaryDimension + 3))) := by
    funext t
    ext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i) i
    · change s + (t - s) * 1 + (y t - y s) * 0 = t
      ring
    · change y s + (t - s) * 0 + (y t - y s) * 1 = y t
      ring
    · change δ + (t - s) * 0 + (y t - y s) * 0 = δ
      ring
    · change η j + (t - s) * 0 + (y t - y s) * 0 = η j
      ring
  change HasDerivAt (fun t => x + (t - s) • layerBaseFlowTimeDirection S +
    (y t - y s) • layerBaseFlowStateDirection S)
    (0 + 1 • layerBaseFlowTimeDirection S + y' • layerBaseFlowStateDirection S) s at hd
  rw [heq] at hd
  simpa only [zero_add, one_smul] using hd

/-- The time and input chain terms use the same real base flow whose
holomorphic input derivative defines the rectified field.
Source: 07-regular.tex:68–81; 10-terminal.tex:846–889. -/
theorem layer_rectified_base_chain {S : LayerSpec} {v : ℝ}
    {U : Set (LayerBaseParameters S × ℝ)} {ε : ℝ}
    {Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ}
    (hΦ : AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)))
    (hode : ∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => Φ (w, t)) (layerBaseField S (w.1, s, Φ (w, s))) s)
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))} (hW : IsOpen W)
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (hV : AnalyticOnNhd ℂ V W)
    (hreal : ∀ x : Space (S.ordinaryDimension + 3), realIntoComplex x ∈ W →
      layerBaseFlowCoordinates S v x ∈ U ×ˢ Ioo (-ε) (1 + ε) ∧
      V (realIntoComplex x) = (Φ (layerBaseFlowCoordinates S v x) : ℂ))
    (η : Space S.ordinaryDimension) (δ : ℝ) {y : ℝ → ℝ} {y' s : ℝ}
    (hy : HasDerivAt y y' s) (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : realIntoComplex (Fin.cons s (Fin.cons (y s) (Fin.cons δ η))) ∈ W) :
    HasDerivAt (fun t => Φ ((((η, δ), v + y t), t)))
      (layerBaseField S ((η, δ), s, Φ ((((η, δ), v + y s), s))) +
        (fderiv ℂ V (realIntoComplex (Fin.cons s (Fin.cons (y s) (Fin.cons δ η))))
          (realIntoComplex (layerBaseFlowStateDirection S))).re * y') s := by
  let x : Space (S.ordinaryDimension + 3) := Fin.cons s (Fin.cons (y s) (Fin.cons δ η))
  let f : Space (S.ordinaryDimension + 3) → ℝ := fun x => Φ (layerBaseFlowCoordinates S v x)
  let O := layerBaseFlowCoordinates S v ⁻¹' (U ×ˢ Ioo (-ε) (1 + ε))
  have hf : AnalyticOnNhd ℝ f O := fun x hx =>
    (hΦ _ hx).comp (layerBaseFlowCoordinates_analytic S v x)
  have hfx := (hf x (hreal x hx).1).differentiableAt.hasFDerivAt
  have hD := holomorphic_extension_direction hW hV hf hreal x (layerBaseFlowStateDirection S) hx
  let e := layerBaseFlowTimeDirection S
  have ht : HasDerivAt (fun t : ℝ => (Fin.cons t (Fin.cons (y s) (Fin.cons δ η)) : Space (S.ordinaryDimension + 3))) e s := by
    simpa only [zero_smul, add_zero] using
      layer_base_coordinate_path_derivative S η δ (hasDerivAt_const s (y s))
  have htime : fderiv ℝ f x e = layerBaseField S ((η, δ), s, Φ ((((η, δ), v + y s), s))) := by
    exact (hfx.comp_hasDerivAt s ht).unique (hode ((η, δ), v + y s) (hreal x hx).1.1 s hs)
  dsimp only [e] at htime
  have hp := layer_base_coordinate_path_derivative S η δ hy
  have hd := hfx.comp_hasDerivAt s hp
  have hDr : (fderiv ℂ V (realIntoComplex x)
      (realIntoComplex (layerBaseFlowStateDirection S))).re =
      fderiv ℝ f x (layerBaseFlowStateDirection S) := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hD
  simpa only [ContinuousLinearMap.map_add, map_smul, smul_eq_mul, htime, ← hDr,
    mul_comm y', f, x, layerBaseFlowCoordinates_cons, Function.comp_def] using hd

end Hilbert16.RawPackets
