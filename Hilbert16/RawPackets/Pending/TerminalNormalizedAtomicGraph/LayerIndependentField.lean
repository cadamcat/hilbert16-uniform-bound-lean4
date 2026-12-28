import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.TerminalAnnuli.MixedField
/-! # Independent layer amplitudes on the full physical time interval -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

def layerIndependentPoint (S : LayerSpec) (w : LayerFinitePoint S) : LayerFinitePoint S :=
  ((0, w.1.2), w.2)

def layerIndependentField (S : LayerSpec) (w : LayerFinitePoint S) : ℝ :=
  S.field.realValue (layerFiniteArgument S (layerIndependentPoint S w))

theorem layerIndependentPoint_analytic (S : LayerSpec) (w : LayerFinitePoint S) :
    AnalyticAt ℝ (layerIndependentPoint S) w :=
  (analyticAt_const.prod (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd

theorem layerIndependentField_formula (S : LayerSpec) (p : LayerFiniteParameters S) (t z : ℝ) :
    layerIndependentField S (p, t, z) = S.field.realValue
      (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) p.2.1)
        p.2.2.1) (fun _ : Fin 1 => z + S.base.stateCenter)) p.2.2.2.2) := by
  have he : layerProfiles S.left 0 t p.2.1 = p.2.1 := by ext j; simp [layerProfiles]
  have hd : layerProfiles S.right 0 (1 - t) p.2.2.1 = p.2.2.1 := by ext j; simp [layerProfiles]
  simp only [layerIndependentField, layerFiniteArgument, layerIndependentPoint, he, hd]

theorem layerIndependentField_zero (S : LayerSpec) (p : LayerFiniteParameters S) (t z : ℝ)
    (he : p.2.1 = 0) (hd : p.2.2.1 = 0) : layerIndependentField S (p, t, z) = 0 := by
  rw [layerIndependentField_formula, he, hd]
  change (S.field.value (complexify _)).re = 0
  have ht : complexify (fun _ : Fin 1 => t) = (fun _ : Fin 1 => (t : ℂ)) := rfl
  have hz : complexify (fun _ : Fin 1 => z + S.base.stateCenter) =
      (fun _ : Fin 1 => ((z + S.base.stateCenter : ℝ) : ℂ)) := rfl
  have hl : complexify (0 : Space S.left.count) = 0 := by ext j; simp [complexify]
  have hr : complexify (0 : Space S.right.count) = 0 := by ext j; simp [complexify]
  simpa only [complexify_append, ht, hz, hl, hr, Complex.zero_re] using
    congrArg Complex.re (S.zero_layers (t : ℂ) ((z + S.base.stateCenter : ℝ) : ℂ) (complexify p.2.2.2.2))

/-- Compact independent amplitudes retain one Lipschitz constant for every
physical time in the closed interval, with state and parameter room beyond
the compact box. Source: 10-terminal.tex:973–1029. -/
theorem layerIndependentField_lipschitz (S : LayerSpec) (α β σ R : ℝ)
    (hα : α < S.profileRadius) (hσ : σ < S.base.parameterRadius) (hR : R < S.base.stateBound) :
    ∃ L, LipschitzOnWith L (layerIndependentField S)
      (layerFiniteParameterBox S 0 α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) := by
  have ha : AnalyticOnNhd ℝ (layerIndependentField S)
      (layerFiniteParameterBox S 0 α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) := by
    intro w hw
    have hq : w.1.1 = 0 := le_antisymm hw.1.1.2 hw.1.1.1
    have hid : layerIndependentPoint S w = w := by simp only [layerIndependentPoint, ← hq]
    have hm : layerIndependentPoint S w ∈ layerFiniteDomain S := by
      rw [hid]
      exact layerFiniteBox_subset S 0 α β σ R hα hσ hR hw
    have harg : AnalyticAt ℝ (fun x => layerFiniteArgument S (layerIndependentPoint S x)) w :=
      (layerFiniteArguments_analytic S _).2.comp (f := layerIndependentPoint S)
        (layerIndependentPoint_analytic S w)
    exact (bounded_field_real_analytic S.field _ hm.2).comp
      (f := fun x => layerFiniteArgument S (layerIndependentPoint S x)) harg
  have hc : IsCompact (layerFiniteParameterBox S 0 α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) :=
    (layerFiniteParameterBox_compact S 0 α β σ).prod (isCompact_Icc.prod isCompact_Icc)
  exact (show ContDiffOn ℝ 1 (layerIndependentField S) _ from
    fun w hw => (ha w hw).contDiffAt.contDiffWithinAt).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc (0 : ℝ) 0).prod ((convex_closedBall (0 : Space S.left.count) α).prod
      ((convex_closedBall (0 : Space S.right.count) α).prod
        ((convex_closedBall S.base.stateCenter β).prod (convex_closedBall S.base.parameterCenter σ)))) |>.prod
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-R) R))) hc

end Hilbert16.RawPackets
