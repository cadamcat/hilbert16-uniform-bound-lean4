import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.StableRealField
/-! # Independent ordinary fields on fixed endpoint strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- The inverse clock is independent of the two reanchored amplitudes. -/
def layerStripTime (A : ℝ) (left : Bool) (δ s : ℝ) : ℝ :=
  if left then A * δ * s else 1 - A * δ * (1 - s)

def layerStripBaseArgument (S : LayerSpec) (A : ℝ) (left : Bool)
    (w : LayerFinitePoint S) : Space (1 + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (fun _ : Fin 1 => layerStripTime A left w.1.1 w.2.1)
    (fun _ : Fin 1 => w.2.2 + S.base.stateCenter)) w.1.2.2.2.2

def layerStripArgument (S : LayerSpec) (A : ℝ) (left : Bool)
    (w : LayerFinitePoint S) :
    Space (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append
    (fun _ : Fin 1 => layerStripTime A left w.1.1 w.2.1)
    (layerProfiles S.left A w.2.1 w.1.2.1))
    (layerProfiles S.right A (1 - w.2.1) w.1.2.2.1))
    (fun _ : Fin 1 => w.2.2 + S.base.stateCenter)) w.1.2.2.2.2

private theorem analytic_append {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n m : ℕ} {f : X → Space n} {g : X → Space m} {w : X}
    (hf : AnalyticAt ℝ f w) (hg : AnalyticAt ℝ g w) :
    AnalyticAt ℝ (fun x => Fin.append (f x) (g x)) w := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left, Function.comp_def, ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt _).comp hf
  · simpa only [Fin.append_right, Function.comp_def, ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj j : Space m →L[ℝ] ℝ).analyticAt _).comp hg

theorem layerStripArguments_analytic (S : LayerSpec) (A : ℝ) (left : Bool)
    (w : LayerFinitePoint S) :
    AnalyticAt ℝ (layerStripBaseArgument S A left) w ∧
      AnalyticAt ℝ (layerStripArgument S A left) w := by
  have hδ : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.1.1) w :=
    analyticAt_fst.comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.2.1) w :=
    analyticAt_fst.comp analyticAt_snd
  have ht : AnalyticAt ℝ (fun w : LayerFinitePoint S => layerStripTime A left w.1.1 w.2.1) w := by
    cases left
    · exact analyticAt_const.sub ((analyticAt_const.mul hδ).mul (analyticAt_const.sub hs))
    · exact (analyticAt_const.mul hδ).mul hs
  have hz : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.2.2 + S.base.stateCenter) w :=
    (analyticAt_snd.comp analyticAt_snd).add analyticAt_const
  have he : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.1.2.1) w :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have hd : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.1.2.2.1) w :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
  have hη : AnalyticAt ℝ (fun w : LayerFinitePoint S => w.1.2.2.2.2) w :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)))
  have hE : AnalyticAt ℝ (fun w : LayerFinitePoint S => layerProfiles S.left A w.2.1 w.1.2.1) w :=
    AnalyticAt.pi fun j => layerProfiles_coord_analytic S.left j analyticAt_const hs
      (((ContinuousLinearMap.proj j : Space S.left.count →L[ℝ] ℝ).analyticAt _).comp he)
  have hH : AnalyticAt ℝ (fun w : LayerFinitePoint S => layerProfiles S.right A (1 - w.2.1) w.1.2.2.1) w :=
    AnalyticAt.pi fun j => layerProfiles_coord_analytic S.right j analyticAt_const (analyticAt_const.sub hs)
      (((ContinuousLinearMap.proj j : Space S.right.count →L[ℝ] ℝ).analyticAt _).comp hd)
  exact ⟨analytic_append (analytic_append (AnalyticAt.pi fun _ => ht)
      (AnalyticAt.pi fun _ => hz)) hη,
    analytic_append (analytic_append (analytic_append (analytic_append
      (AnalyticAt.pi fun _ => ht) hE) hH) (AnalyticAt.pi fun _ => hz)) hη⟩

def layerStripDomain (S : LayerSpec) (A : ℝ) (left : Bool) : Set (LayerFinitePoint S) :=
  {w | complexify (layerStripBaseArgument S A left w) ∈ S.base.field.domain ∧
    complexify (layerStripArgument S A left w) ∈ S.field.domain}

def layerStripField (S : LayerSpec) (A : ℝ) (left : Bool) (w : LayerFinitePoint S) : ℝ :=
  A * w.1.1 * S.base.field.realValue (layerStripBaseArgument S A left w) +
    A * S.field.realValue (layerStripArgument S A left w)

theorem layerStripDomain_open (S : LayerSpec) (A : ℝ) (left : Bool) :
    IsOpen (layerStripDomain S A left) := by
  have hb := continuous_iff_continuousAt.mpr fun w => (layerStripArguments_analytic S A left w).1.continuousAt
  have hl := continuous_iff_continuousAt.mpr fun w => (layerStripArguments_analytic S A left w).2.continuousAt
  exact (S.base.field.domain_open.preimage ((complexifyLinear _).continuous.comp hb)).inter
    (S.field.domain_open.preimage ((complexifyLinear _).continuous.comp hl))

theorem layerStripField_analytic (S : LayerSpec) (A : ℝ) (left : Bool) :
    AnalyticOnNhd ℝ (layerStripField S A left) (layerStripDomain S A left) := by
  intro w hw
  exact ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_fst)).mul
    ((bounded_field_real_analytic S.base.field _ hw.1).comp
      (layerStripArguments_analytic S A left w).1)).add
    (analyticAt_const.mul ((bounded_field_real_analytic S.field _ hw.2).comp
      (layerStripArguments_analytic S A left w).2))

theorem layerStripTime_mem (A : ℝ) (left : Bool) {δ s : ℝ}
    (hA : 0 < A) (hδ : δ ∈ Icc (0 : ℝ) (1 / A)) (hs : s ∈ Icc (0 : ℝ) 1) :
    layerStripTime A left δ s ∈ Icc (0 : ℝ) 1 := by
  have hd : 0 ≤ A * δ := mul_nonneg hA.le hδ.1
  have hd1 : A * δ ≤ 1 := by
    calc
      A * δ ≤ A * (1 / A) := mul_le_mul_of_nonneg_left hδ.2 hA.le
      _ = 1 := by field_simp
  cases left
  · have ht0 := mul_nonneg hd (sub_nonneg.mpr hs.2)
    have ht1 := (mul_le_mul_of_nonneg_left (show 1 - s ≤ 1 by linarith [hs.1]) hd).trans
      (show A * δ * 1 ≤ 1 by simpa only [mul_one] using hd1)
    simpa only [layerStripTime, Bool.false_eq_true, ite_false, mul_one, mem_Icc] using
      (show 0 ≤ 1 - A * δ * (1 - s) ∧ 1 - A * δ * (1 - s) ≤ 1 by
        constructor <;> linarith)
  · exact ⟨mul_nonneg hd hs.1,
      (mul_le_mul_of_nonneg_left hs.2 hd).trans (by simpa using hd1)⟩

theorem layerStripBox_subset (S : LayerSpec) (A : ℝ) (left : Bool) (α β σ R : ℝ)
    (hA : 0 < A) (hα : α < S.profileRadius) (hσ : σ < S.base.parameterRadius)
    (hR : R < S.base.stateBound) :
    layerFiniteParameterBox S (1 / A) α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R ⊆
      layerStripDomain S A left := by
  intro w hw
  have hts := layerStripTime_mem A left hA hw.1.1 hw.2.1
  have ht : ∃ t ∈ Icc (0 : ℝ) 1,
      ‖(layerStripTime A left w.1.1 w.2.1 : ℂ) - (t : ℂ)‖ < S.base.stateSlack :=
    ⟨_, hts, by simpa using S.base.stateSlack_positive⟩
  have hz : ‖((w.2.2 + S.base.stateCenter : ℝ) : ℂ) - (S.base.stateCenter : ℂ)‖ < S.base.stateBound := by
    simpa only [← Complex.ofReal_sub, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
      using (abs_le.mpr hw.2.2).trans_lt hR
  have hη : ‖complexify w.1.2.2.2.2 - complexify S.base.parameterCenter‖ < S.base.parameterRadius := by
    rw [Hilbert16.TerminalModels.norm_complexify_sub]
    exact (show ‖w.1.2.2.2.2 - S.base.parameterCenter‖ ≤ σ by
      simpa only [mem_closedBall, dist_eq_norm] using hw.1.2.2.2.2).trans_lt hσ
  have hE : ‖complexify (layerProfiles S.left A w.2.1 w.1.2.1)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact ((layerProfiles_norm_le _ _ _ _ hA.le hw.2.1.1).trans
      (by simpa only [mem_closedBall, dist_zero_right] using hw.1.2.1)).trans_lt hα
  have hH : ‖complexify (layerProfiles S.right A (1 - w.2.1) w.1.2.2.1)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact ((layerProfiles_norm_le _ _ _ _ hA.le (sub_nonneg.mpr hw.2.1.2)).trans
      (by simpa only [mem_closedBall, dist_zero_right] using hw.1.2.2.1)).trans_lt hα
  have htVector : complexify (fun _ : Fin 1 => layerStripTime A left w.1.1 w.2.1) =
      (fun _ : Fin 1 => (layerStripTime A left w.1.1 w.2.1 : ℂ)) := rfl
  have hzVector : complexify (fun _ : Fin 1 => w.2.2 + S.base.stateCenter) =
      (fun _ : Fin 1 => ((w.2.2 + S.base.stateCenter : ℝ) : ℂ)) := rfl
  constructor
  · simpa only [layerStripBaseArgument, complexify_append, htVector, hzVector] using
      S.base.field_room _ _ _ ht hz hη
  · simpa only [layerStripArgument, complexify_append, htVector, hzVector] using
      S.larger_room _ _ _ _ _ ht hE hH hz hη

/-- A fixed fast length leaves a compact independent parameter box with
ordinary analytic dependence, including the inverse-clock zero face.
Source: 10-terminal.tex:890–945,973–1029; 07-regular.tex:68–81. -/
theorem layerStripField_bounds (S : LayerSpec) (A : ℝ) (left : Bool) (α β σ R : ℝ)
    (hA : 0 < A) (hα : α < S.profileRadius) (hσ : σ < S.base.parameterRadius)
    (hR : R < S.base.stateBound) :
    ∃ L B, 0 ≤ B ∧ LipschitzOnWith L (layerStripField S A left)
      (layerFiniteParameterBox S (1 / A) α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∧
      ∀ w ∈ layerFiniteParameterBox S (1 / A) α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R,
        |layerStripField S A left w| ≤ B := by
  have ha := (layerStripField_analytic S A left).mono (layerStripBox_subset S A left α β σ R hA hα hσ hR)
  have hc : IsCompact (layerFiniteParameterBox S (1 / A) α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) :=
    (layerFiniteParameterBox_compact S _ _ _ _).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨L, hL⟩ := (show ContDiffOn ℝ 1 (layerStripField S A left) _ from
    fun w hw => (ha w hw).contDiffAt.contDiffWithinAt).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc (0 : ℝ) (1 / A)).prod ((convex_closedBall (0 : Space S.left.count) α).prod
      ((convex_closedBall (0 : Space S.right.count) α).prod
        ((convex_closedBall S.base.stateCenter β).prod (convex_closedBall S.base.parameterCenter σ)))) |>.prod
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-R) R))) hc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  exact ⟨L, max B 0, le_max_right _ _, hL,
    fun w hw => (show |layerStripField S A left w| ≤ B from by
      simpa only [Real.norm_eq_abs] using hB w hw).trans (le_max_left _ _)⟩

end Hilbert16.RawPackets
