import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
/-! # The independent shifted unforced base field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

abbrev LayerBaseParameters (S : LayerSpec) := Space S.ordinaryDimension × ℝ
abbrev LayerBasePoint (S : LayerSpec) := LayerBaseParameters S × ℝ × ℝ

def layerBasePoint (S : LayerSpec) (w : LayerBasePoint S) : LayerMiddlePoint S :=
  (((0, 0, 0, S.base.stateCenter, w.1.1), w.1.2), w.2)

def layerBaseField (S : LayerSpec) (w : LayerBasePoint S) : ℝ :=
  layerMiddleField S (layerBasePoint S w)

theorem layerBaseField_formula (S : LayerSpec) (η : Space S.ordinaryDimension) (δ t z : ℝ) :
    layerBaseField S ((η, δ), t, z) = (1 - 2 * δ) * S.base.field.realValue
      (Fin.append (Fin.append (fun _ : Fin 1 => layerMiddleTime δ t)
        (fun _ : Fin 1 => z + S.base.stateCenter)) η) := by
  simp only [layerBaseField, layerBasePoint, layerMiddleField, layerMiddleBaseArgument, zero_mul, add_zero]

theorem layerBasePoint_analytic (S : LayerSpec) (w : LayerBasePoint S) :
    AnalyticAt ℝ (layerBasePoint S) w := by
  have hη : AnalyticAt ℝ (fun w : LayerBasePoint S => w.1.1) w :=
    analyticAt_fst.comp analyticAt_fst
  have hδ : AnalyticAt ℝ (fun w : LayerBasePoint S => w.1.2) w :=
    analyticAt_snd.comp analyticAt_fst
  have hp : AnalyticAt ℝ (fun w : LayerBasePoint S =>
      ((0 : ℝ), (0 : Space S.left.count), (0 : Space S.right.count), S.base.stateCenter, w.1.1)) w :=
    analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod hη)))
  exact (hp.prod hδ).prod analyticAt_snd

def layerBaseParameterBox (S : LayerSpec) (σ : ℝ) : Set (LayerBaseParameters S) :=
  closedBall S.base.parameterCenter σ ×ˢ Icc (0 : ℝ) (1 / 2)

/-- The base field on the full independent shift box has bounded analytic
dependence on time, state and ordinary parameters.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layerBaseField_bounds (S : LayerSpec) (σ R : ℝ)
    (hσ : σ < S.base.parameterRadius) (hR : R < S.base.stateBound) :
    ∃ L M, 0 ≤ M ∧ LipschitzOnWith L (layerBaseField S)
      (layerBaseParameterBox S σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∧
      ∀ w ∈ layerBaseParameterBox S σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R,
        |layerBaseField S w| ≤ M := by
  have ha : AnalyticOnNhd ℝ (layerBaseField S)
      (layerBaseParameterBox S σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) := by
    intro w hw
    have hη : ‖w.1.1 - S.base.parameterCenter‖ < S.base.parameterRadius :=
      (show ‖w.1.1 - S.base.parameterCenter‖ ≤ σ by
        simpa only [mem_closedBall, dist_eq_norm] using hw.1.1).trans_lt hσ
    have hm : layerBasePoint S w ∈ layerMiddleDomain S :=
      layerMiddleDomain_mem S (0, 0, 0, S.base.stateCenter, w.1.1) w.1.2 w.2.1 w.2.2
        (by norm_num) hw.1.2 hw.2.1 (by simpa using S.profileRadius_positive)
        (by simpa using S.profileRadius_positive) ((abs_le.mpr hw.2.2).trans_lt hR) hη
    exact (layerMiddleField_analytic S _ hm).comp (f := layerBasePoint S) (layerBasePoint_analytic S w)
  have hc : IsCompact (layerBaseParameterBox S σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨L, hL⟩ := (show ContDiffOn ℝ 1 (layerBaseField S) _ from
    fun w hw => (ha w hw).contDiffAt.contDiffWithinAt).exists_lipschitzOnWith (by norm_num)
      (((convex_closedBall S.base.parameterCenter σ).prod (convex_Icc (0 : ℝ) (1 / 2))).prod
        ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-R) R))) hc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  exact ⟨L, max M 0, le_max_right _ _, hL,
    fun w hw => (show |layerBaseField S w| ≤ M by simpa only [Real.norm_eq_abs] using hM w hw).trans
      (le_max_left _ _)⟩

end Hilbert16.RawPackets
