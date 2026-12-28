import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularComplexExtension
/-! # A common holomorphic room about the recentered base flow -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ComplexExtension
open scoped Topology

def layerBaseFlowCoordinates (S : LayerSpec) (v : ℝ) (x : Space (S.ordinaryDimension + 3)) :
    (LayerBaseParameters S × ℝ) × ℝ :=
  (((fun j => x j.succ.succ.succ, x (0 : Fin (S.ordinaryDimension + 1)).succ.succ),
    v + x (0 : Fin (S.ordinaryDimension + 2)).succ), x 0)

theorem layerBaseFlowCoordinates_analytic (S : LayerSpec) (v : ℝ)
    (x : Space (S.ordinaryDimension + 3)) : AnalyticAt ℝ (layerBaseFlowCoordinates S v) x := by
  have ha (i : Fin (S.ordinaryDimension + 3)) :
      AnalyticAt ℝ (fun x : Space (S.ordinaryDimension + 3) => x i) x :=
    (ContinuousLinearMap.proj i : Space (S.ordinaryDimension + 3) →L[ℝ] ℝ).analyticAt x
  have hp : AnalyticAt ℝ (fun x : Space (S.ordinaryDimension + 3) =>
      fun j : Fin S.ordinaryDimension => x j.succ.succ.succ) x :=
    AnalyticAt.pi fun j => ha j.succ.succ.succ
  exact ((hp.prod (ha (0 : Fin (S.ordinaryDimension + 1)).succ.succ)).prod
    (analyticAt_const.add (ha (0 : Fin (S.ordinaryDimension + 2)).succ))).prod (ha 0)

theorem layerBaseFlowCoordinates_cons (S : LayerSpec) (v s y δ : ℝ)
    (η : Space S.ordinaryDimension) :
    layerBaseFlowCoordinates S v (Fin.cons s (Fin.cons y (Fin.cons δ η))) =
      (((η, δ), v + y), s) := rfl

def layerBaseFlowStateDirection (S : LayerSpec) : Space (S.ordinaryDimension + 3) :=
  Fin.cons 0 (Fin.cons 1 (Fin.cons 0 0))

/-- The holomorphic base flow is centered at the actual limiting input,
with independent ordinary parameters and independent slow shift. One
common complex neighborhood of the closed slow interval retains bounded
states and a uniform positive lower bound for its input derivative.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layer_base_flow_complex_extension (S : LayerSpec) (η : Space S.ordinaryDimension)
    (v : ℝ) {U : Set (LayerBaseParameters S × ℝ)} (hU : IsOpen U)
    {ε : ℝ} (hε : 0 < ε) {Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ}
    (hΦ : AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)))
    (hbase : ((η, 0), v) ∈ U)
    (hstate : ∀ s ∈ Icc (0 : ℝ) 1, |Φ (((η, 0), v), s)| < S.base.stateBound)
    (hregular : ∀ s ∈ Icc (0 : ℝ) 1,
      deriv (fun y : ℝ => Φ (((η, 0), y), s)) v ≠ 0) :
    ∃ (W : Set (ComplexSpace (S.ordinaryDimension + 3)))
      (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ) (d : ℝ),
      IsOpen W ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        realIntoComplex (Fin.cons s (Fin.cons 0 (Fin.cons 0 η))) ∈ W) ∧
      AnalyticOnNhd ℂ V W ∧
      (∀ x : Space (S.ordinaryDimension + 3), realIntoComplex x ∈ W →
        layerBaseFlowCoordinates S v x ∈ U ×ˢ Ioo (-ε) (1 + ε) ∧
        V (realIntoComplex x) = (Φ (layerBaseFlowCoordinates S v x) : ℂ)) ∧
      0 < d ∧ (∀ x ∈ W, ‖V x‖ < S.base.stateBound) ∧
      ∀ x ∈ W, d ≤ ‖fderiv ℂ V x (realIntoComplex (layerBaseFlowStateDirection S))‖ := by
  let c : ℝ → Space (S.ordinaryDimension + 3) := fun s =>
    Fin.cons s (Fin.cons 0 (Fin.cons 0 η))
  have hc : Continuous c := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i) i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  let K := c '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image hc
  have hKne : K.Nonempty := ⟨c 0, 0, by norm_num, rfl⟩
  let O := layerBaseFlowCoordinates S v ⁻¹' (U ×ˢ Ioo (-ε) (1 + ε))
  have hO : IsOpen O := (hU.prod isOpen_Ioo).preimage
    (continuous_iff_continuousAt.mpr fun x => (layerBaseFlowCoordinates_analytic S v x).continuousAt)
  let f : Space (S.ordinaryDimension + 3) → ℝ := fun x => Φ (layerBaseFlowCoordinates S v x)
  have hf : AnalyticOnNhd ℝ f O := fun x hx =>
    (hΦ _ hx).comp (f := layerBaseFlowCoordinates S v) (layerBaseFlowCoordinates_analytic S v x)
  have hKO : K ⊆ O := by
    rintro _ ⟨s, hs, rfl⟩
    change (((η, 0), v + 0), s) ∈ U ×ˢ Ioo (-ε) (1 + ε)
    exact ⟨by simpa using hbase, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hD : ∀ x ∈ K, fderiv ℝ f x (layerBaseFlowStateDirection S) ≠ 0 := by
    rintro _ ⟨s, hs, rfl⟩
    let e := layerBaseFlowStateDirection S
    have hp : HasDerivAt (fun y : ℝ => c s + y • e) e 0 := by
      convert (hasDerivAt_const (0 : ℝ) (c s)).add ((hasDerivAt_id (0 : ℝ)).smul_const e) using 1 <;>
        first | rfl | simp only [zero_add, one_smul]
    have hfp : HasFDerivAt f (fderiv ℝ f (c s)) (c s + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using (hf (c s) (hKO ⟨s, hs, rfl⟩)).differentiableAt.hasFDerivAt
    have hd := hfp.comp_hasDerivAt (0 : ℝ) hp
    have heq (y : ℝ) : f (c s + y • e) = Φ (((η, 0), v + y), s) := by
      have hid : c s + y • e = Fin.cons s (Fin.cons y (Fin.cons 0 η)) := by
        ext i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i) i
        · change s + y * 0 = s
          ring
        · change 0 + y * 1 = y
          ring
        · change 0 + y * 0 = (0 : ℝ)
          ring
        · change η _ + y * 0 = η _
          ring
      rw [hid]
      rfl
    have hd' : HasDerivAt (fun y : ℝ => Φ (((η, 0), v + y), s))
        (fderiv ℝ f (c s) e) 0 := by simpa only [Function.comp_def, heq] using hd
    have hslice : DifferentiableAt ℝ (fun y : ℝ => Φ (((η, 0), y), s)) v :=
      ((hΦ (((η, 0), v), s) ⟨hbase, by constructor <;> linarith [hs.1, hs.2]⟩).comp
        (f := fun y : ℝ => (((η, (0 : ℝ)), y), s))
        ((analyticAt_const.prod analyticAt_id).prod analyticAt_const)).differentiableAt
    have houter : HasDerivAt (fun y : ℝ => Φ (((η, 0), y), s))
        (deriv (fun y : ℝ => Φ (((η, 0), y), s)) v) (v + id (0 : ℝ)) := by
      simpa only [id_eq, add_zero] using hslice.hasDerivAt
    have hder := houter.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add v)
    have hid := hd'.unique (by simpa only [add_zero, mul_one, Function.comp_def] using hder)
    rw [hid]
    exact hregular s hs
  have hb : ∀ x ∈ K, |f x| < S.base.stateBound := by
    rintro _ ⟨s, hs, rfl⟩
    simpa only [f, c, layerBaseFlowCoordinates_cons, add_zero] using hstate s hs
  obtain ⟨W, V, d, hWo, hKW, hV, hreal, hd, hbnd, hder⟩ :=
    regular_complex_extension_near_compact hO hf hK hKne hKO
      (layerBaseFlowStateDirection S) hD S.base.stateBound hb
  exact ⟨W, V, d, hWo, fun s hs => hKW _ ⟨s, hs, rfl⟩, hV, hreal, hd, hbnd, hder⟩

end Hilbert16.RawPackets
