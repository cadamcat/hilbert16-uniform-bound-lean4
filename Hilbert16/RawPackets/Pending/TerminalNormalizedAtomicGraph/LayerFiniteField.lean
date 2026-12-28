import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.StableRealField
/-! # Ordinary layer fields on compact independent argument boxes -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

abbrev LayerFiniteParameters (S : LayerSpec) :=
  LayerArguments S.left.count S.right.count S.ordinaryDimension

abbrev LayerFinitePoint (S : LayerSpec) := LayerFiniteParameters S × ℝ × ℝ

def layerFiniteBaseArgument (S : LayerSpec) (w : LayerFinitePoint S) :
    Space (1 + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (fun _ : Fin 1 => w.2.1)
    (fun _ : Fin 1 => w.2.2 + S.base.stateCenter)) w.1.2.2.2.2

def layerFiniteArgument (S : LayerSpec) (w : LayerFinitePoint S) :
    Space (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => w.2.1)
    (layerProfiles S.left w.1.1 w.2.1 w.1.2.1))
    (layerProfiles S.right w.1.1 (1 - w.2.1) w.1.2.2.1))
    (fun _ : Fin 1 => w.2.2 + S.base.stateCenter)) w.1.2.2.2.2

private theorem analytic_append {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n m : ℕ} {f : X → Space n} {g : X → Space m} {w : X}
    (hf : AnalyticAt ℝ f w) (hg : AnalyticAt ℝ g w) :
    AnalyticAt ℝ (fun x => Fin.append (f x) (g x)) w := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left, Function.comp_def, ContinuousLinearMap.proj_apply] using ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt _).comp hf
  · simpa only [Fin.append_right, Function.comp_def, ContinuousLinearMap.proj_apply] using ((ContinuousLinearMap.proj j : Space m →L[ℝ] ℝ).analyticAt _).comp hg

theorem layerFiniteArguments_analytic (S : LayerSpec) (w : LayerFinitePoint S) :
    AnalyticAt ℝ (layerFiniteBaseArgument S) w ∧
      AnalyticAt ℝ (layerFiniteArgument S) w := by
  have hq : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.1.1) w :=
    analyticAt_fst.comp analyticAt_fst
  have ht : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.2.1) w :=
    analyticAt_fst.comp analyticAt_snd
  have hz : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.2.2 + S.base.stateCenter) w :=
    (analyticAt_snd.comp analyticAt_snd).add analyticAt_const
  have he : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.1.2.1) w :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have hd : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.1.2.2.1) w :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
  have hη : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.1.2.2.2.2) w :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)))
  have hE : AnalyticAt ℝ (fun w : LayerFinitePoint S => layerProfiles S.left w.1.1 w.2.1 w.1.2.1) w :=
    AnalyticAt.pi fun j => layerProfiles_coord_analytic S.left j hq ht (((ContinuousLinearMap.proj j : Space S.left.count →L[ℝ] ℝ).analyticAt _).comp he)
  have hH : AnalyticAt ℝ (fun w : LayerFinitePoint S => layerProfiles S.right w.1.1 (1 - w.2.1) w.1.2.2.1) w :=
    AnalyticAt.pi fun j => layerProfiles_coord_analytic S.right j hq (analyticAt_const.sub ht) (((ContinuousLinearMap.proj j : Space S.right.count →L[ℝ] ℝ).analyticAt _).comp hd)
  exact ⟨analytic_append (analytic_append (AnalyticAt.pi fun _ => ht)
      (AnalyticAt.pi fun _ => hz)) hη,
    analytic_append (analytic_append (analytic_append (analytic_append
      (AnalyticAt.pi fun _ => ht) hE) hH) (AnalyticAt.pi fun _ => hz)) hη⟩

def layerFiniteDomain (S : LayerSpec) : Set (LayerFinitePoint S) :=
  {w | complexify (layerFiniteBaseArgument S w) ∈ S.base.field.domain ∧
    complexify (layerFiniteArgument S w) ∈ S.field.domain}

def layerFiniteField (S : LayerSpec) (w : LayerFinitePoint S) : ℝ :=
  S.base.field.realValue (layerFiniteBaseArgument S w) +
    w.1.1 * S.field.realValue (layerFiniteArgument S w)

theorem layerFiniteDomain_open (S : LayerSpec) : IsOpen (layerFiniteDomain S) := by
  have hb := continuous_iff_continuousAt.mpr fun w => (layerFiniteArguments_analytic S w).1.continuousAt
  have hl := continuous_iff_continuousAt.mpr fun w => (layerFiniteArguments_analytic S w).2.continuousAt
  exact (S.base.field.domain_open.preimage ((complexifyLinear _).continuous.comp hb)).inter
    (S.field.domain_open.preimage ((complexifyLinear _).continuous.comp hl))

theorem layerFiniteField_analytic (S : LayerSpec) :
    AnalyticOnNhd ℝ (layerFiniteField S) (layerFiniteDomain S) := by
  intro w hw
  exact ((bounded_field_real_analytic S.base.field _ hw.1).comp
      (layerFiniteArguments_analytic S w).1).add
    ((analyticAt_fst.comp analyticAt_fst).mul
      ((bounded_field_real_analytic S.field _ hw.2).comp (layerFiniteArguments_analytic S w).2))

def layerFiniteParameterBox (S : LayerSpec) (M α β σ : ℝ) : Set (LayerFiniteParameters S) :=
  Icc (0 : ℝ) M ×ˢ closedBall 0 α ×ˢ closedBall 0 α ×ˢ
    closedBall S.base.stateCenter β ×ˢ closedBall S.base.parameterCenter σ

theorem layerFiniteParameterBox_compact (S : LayerSpec) (M α β σ : ℝ) :
    IsCompact (layerFiniteParameterBox S M α β σ) :=
  isCompact_Icc.prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))

theorem layerFiniteBox_subset (S : LayerSpec) (M α β σ R : ℝ)
    (hα : α < S.profileRadius) (hσ : σ < S.base.parameterRadius) (hR : R < S.base.stateBound) :
    layerFiniteParameterBox S M α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R ⊆ layerFiniteDomain S := by
  intro w hw
  have htime : ∃ t ∈ Icc (0 : ℝ) 1, ‖(w.2.1 : ℂ) - (t : ℂ)‖ < S.base.stateSlack :=
    ⟨w.2.1, hw.2.1, by simpa using S.base.stateSlack_positive⟩
  have hz : ‖((w.2.2 + S.base.stateCenter : ℝ) : ℂ) - (S.base.stateCenter : ℂ)‖ < S.base.stateBound := by
    simpa only [← Complex.ofReal_sub, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
      using (abs_le.mpr hw.2.2).trans_lt hR
  have hη : ‖complexify w.1.2.2.2.2 - complexify S.base.parameterCenter‖ < S.base.parameterRadius := by
    rw [Hilbert16.TerminalModels.norm_complexify_sub]
    exact (show ‖w.1.2.2.2.2 - S.base.parameterCenter‖ ≤ σ by
      simpa only [mem_closedBall, dist_eq_norm] using hw.1.2.2.2.2).trans_lt hσ
  have hE : ‖complexify (layerProfiles S.left w.1.1 w.2.1 w.1.2.1)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact ((layerProfiles_norm_le _ _ _ _ hw.1.1.1 hw.2.1.1).trans
      (by simpa only [mem_closedBall, dist_zero_right] using hw.1.2.1)).trans_lt hα
  have hH : ‖complexify (layerProfiles S.right w.1.1 (1 - w.2.1) w.1.2.2.1)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact ((layerProfiles_norm_le _ _ _ _ hw.1.1.1 (sub_nonneg.mpr hw.2.1.2)).trans
      (by simpa only [mem_closedBall, dist_zero_right] using hw.1.2.2.1)).trans_lt hα
  have htimeVector : complexify (fun _ : Fin 1 => w.2.1) = (fun _ : Fin 1 => (w.2.1 : ℂ)) := rfl
  have hstateVector : complexify (fun _ : Fin 1 => w.2.2 + S.base.stateCenter) =
      (fun _ : Fin 1 => ((w.2.2 + S.base.stateCenter : ℝ) : ℂ)) := rfl
  constructor
  · simpa only [layerFiniteBaseArgument, complexify_append, htimeVector, hstateVector] using
      S.base.field_room _ _ _ htime hz hη
  · simpa only [layerFiniteArgument, complexify_append, htimeVector, hstateVector] using
      S.larger_room _ _ _ _ _ htime hE hH hz hη

/-- The entire independent finite-clock box has one joint Lipschitz bound
and one numerical bound, with room beyond its state and amplitude faces.
Source: 10-terminal.tex:973–1029. -/
theorem layerFiniteField_bounds (S : LayerSpec) (M α β σ R : ℝ)
    (hα : α < S.profileRadius) (hσ : σ < S.base.parameterRadius) (hR : R < S.base.stateBound) :
    ∃ L B, 0 ≤ B ∧
      LipschitzOnWith L (layerFiniteField S)
        (layerFiniteParameterBox S M α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∧
      ∀ w ∈ layerFiniteParameterBox S M α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R,
        |layerFiniteField S w| ≤ B := by
  have ha := (layerFiniteField_analytic S).mono (layerFiniteBox_subset S M α β σ R hα hσ hR)
  have hc : IsCompact (layerFiniteParameterBox S M α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) :=
    (layerFiniteParameterBox_compact S M α β σ).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨L, hL⟩ := (show ContDiffOn ℝ 1 (layerFiniteField S) _ from
    fun w hw => (ha w hw).contDiffAt.contDiffWithinAt).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc (0 : ℝ) M).prod ((convex_closedBall (0 : Space S.left.count) α).prod
      ((convex_closedBall (0 : Space S.right.count) α).prod
        ((convex_closedBall S.base.stateCenter β).prod (convex_closedBall S.base.parameterCenter σ)))) |>.prod
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-R) R))) hc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  exact ⟨L, max B 0, le_max_right _ _, hL,
    fun w hw => (show |layerFiniteField S w| ≤ B from by
      simpa only [Real.norm_eq_abs] using hB w hw).trans (le_max_left _ _)⟩

end Hilbert16.RawPackets
