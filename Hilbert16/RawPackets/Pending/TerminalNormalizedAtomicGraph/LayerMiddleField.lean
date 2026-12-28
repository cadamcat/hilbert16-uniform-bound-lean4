import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.StableRealField
/-! # Independent middle layer fields with a bounded time shift -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

abbrev LayerMiddleParameters (S : LayerSpec) := LayerFiniteParameters S × ℝ
abbrev LayerMiddlePoint (S : LayerSpec) := LayerMiddleParameters S × ℝ × ℝ

def layerMiddleBaseArgument (S : LayerSpec) (w : LayerMiddlePoint S) :
    Space (1 + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (fun _ : Fin 1 => layerMiddleTime w.1.2 w.2.1)
    (fun _ : Fin 1 => w.2.2 + S.base.stateCenter)) w.1.1.2.2.2.2

def layerMiddleArgument (S : LayerSpec) (w : LayerMiddlePoint S) :
    Space (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append
    (fun _ : Fin 1 => layerMiddleTime w.1.2 w.2.1)
    (layerProfiles S.left w.1.1.1 w.2.1 w.1.1.2.1))
    (layerProfiles S.right w.1.1.1 (1 - w.2.1) w.1.1.2.2.1))
    (fun _ : Fin 1 => w.2.2 + S.base.stateCenter)) w.1.1.2.2.2.2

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

theorem layerMiddleArguments_analytic (S : LayerSpec) (w : LayerMiddlePoint S) :
    AnalyticAt ℝ (layerMiddleBaseArgument S) w ∧ AnalyticAt ℝ (layerMiddleArgument S) w := by
  have hp : AnalyticAt ℝ (fun w : LayerMiddlePoint S => w.1.1) w :=
    analyticAt_fst.comp analyticAt_fst
  have hq : AnalyticAt ℝ (fun w : LayerMiddlePoint S => w.1.1.1) w := analyticAt_fst.comp hp
  have hδ : AnalyticAt ℝ (fun w : LayerMiddlePoint S => w.1.2) w := analyticAt_snd.comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun w : LayerMiddlePoint S => w.2.1) w := analyticAt_fst.comp analyticAt_snd
  have ht : AnalyticAt ℝ (fun w : LayerMiddlePoint S => layerMiddleTime w.1.2 w.2.1) w :=
    hδ.add ((analyticAt_const.sub (analyticAt_const.mul hδ)).mul hs)
  have hz : AnalyticAt ℝ (fun w : LayerMiddlePoint S => w.2.2 + S.base.stateCenter) w :=
    (analyticAt_snd.comp analyticAt_snd).add analyticAt_const
  have he : AnalyticAt ℝ (fun w : LayerMiddlePoint S => w.1.1.2.1) w :=
    (analyticAt_fst.comp analyticAt_snd).comp hp
  have hd : AnalyticAt ℝ (fun w : LayerMiddlePoint S => w.1.1.2.2.1) w :=
    (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hp
  have hη : AnalyticAt ℝ (fun w : LayerMiddlePoint S => w.1.1.2.2.2.2) w :=
    (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hp
  have hE : AnalyticAt ℝ (fun w : LayerMiddlePoint S => layerProfiles S.left w.1.1.1 w.2.1 w.1.1.2.1) w :=
    AnalyticAt.pi fun j => layerProfiles_coord_analytic S.left j hq hs
      (((ContinuousLinearMap.proj j : Space S.left.count →L[ℝ] ℝ).analyticAt _).comp he)
  have hH : AnalyticAt ℝ (fun w : LayerMiddlePoint S => layerProfiles S.right w.1.1.1 (1 - w.2.1) w.1.1.2.2.1) w :=
    AnalyticAt.pi fun j => layerProfiles_coord_analytic S.right j hq (analyticAt_const.sub hs)
      (((ContinuousLinearMap.proj j : Space S.right.count →L[ℝ] ℝ).analyticAt _).comp hd)
  exact ⟨analytic_append (analytic_append (AnalyticAt.pi fun _ => ht)
      (AnalyticAt.pi fun _ => hz)) hη,
    analytic_append (analytic_append (analytic_append (analytic_append
      (AnalyticAt.pi fun _ => ht) hE) hH) (AnalyticAt.pi fun _ => hz)) hη⟩

def layerMiddleDomain (S : LayerSpec) : Set (LayerMiddlePoint S) :=
  {w | complexify (layerMiddleBaseArgument S w) ∈ S.base.field.domain ∧
    complexify (layerMiddleArgument S w) ∈ S.field.domain}

/-- This independent field contains no endpoint cut length. -/
def layerMiddleField (S : LayerSpec) (w : LayerMiddlePoint S) : ℝ :=
  (1 - 2 * w.1.2) * S.base.field.realValue (layerMiddleBaseArgument S w) +
    w.1.1.1 * S.field.realValue (layerMiddleArgument S w)

theorem layerMiddleDomain_open (S : LayerSpec) : IsOpen (layerMiddleDomain S) := by
  have hb := continuous_iff_continuousAt.mpr fun w => (layerMiddleArguments_analytic S w).1.continuousAt
  have hl := continuous_iff_continuousAt.mpr fun w => (layerMiddleArguments_analytic S w).2.continuousAt
  exact (S.base.field.domain_open.preimage ((complexifyLinear _).continuous.comp hb)).inter
    (S.field.domain_open.preimage ((complexifyLinear _).continuous.comp hl))

theorem layerMiddleField_analytic (S : LayerSpec) :
    AnalyticOnNhd ℝ (layerMiddleField S) (layerMiddleDomain S) := by
  intro w hw
  have hδ : AnalyticAt ℝ (fun w : LayerMiddlePoint S => w.1.2) w := analyticAt_snd.comp analyticAt_fst
  have hq : AnalyticAt ℝ (fun w : LayerMiddlePoint S => w.1.1.1) w :=
    analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
  exact ((analyticAt_const.sub (analyticAt_const.mul hδ)).mul
    ((bounded_field_real_analytic S.base.field _ hw.1).comp (layerMiddleArguments_analytic S w).1)).add
    (hq.mul ((bounded_field_real_analytic S.field _ hw.2).comp (layerMiddleArguments_analytic S w).2))

theorem layerMiddleDomain_mem (S : LayerSpec) (p : LayerFiniteParameters S) (δ s z : ℝ)
    (hq : 0 ≤ p.1) (hδ : δ ∈ Icc (0 : ℝ) (1 / 2)) (hs : s ∈ Icc (0 : ℝ) 1)
    (he : ‖p.2.1‖ < S.profileRadius) (hd : ‖p.2.2.1‖ < S.profileRadius)
    (hz : |z| < S.base.stateBound) (hη : ‖p.2.2.2.2 - S.base.parameterCenter‖ < S.base.parameterRadius) :
    ((p, δ), s, z) ∈ layerMiddleDomain S := by
  have ht : ∃ t ∈ Icc (0 : ℝ) 1,
      ‖((layerMiddleTime δ s : ℝ) : ℂ) - (t : ℂ)‖ < S.base.stateSlack :=
    ⟨_, layerMiddleTime_mem hδ hs, by simpa using S.base.stateSlack_positive⟩
  have hzc : ‖((z + S.base.stateCenter : ℝ) : ℂ) - (S.base.stateCenter : ℂ)‖ < S.base.stateBound := by
    simpa only [← Complex.ofReal_sub, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] using hz
  have hηc : ‖complexify p.2.2.2.2 - complexify S.base.parameterCenter‖ < S.base.parameterRadius := by
    rwa [Hilbert16.TerminalModels.norm_complexify_sub]
  have hE : ‖complexify (layerProfiles S.left p.1 s p.2.1)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact (layerProfiles_norm_le _ _ _ _ hq hs.1).trans_lt he
  have hH : ‖complexify (layerProfiles S.right p.1 (1 - s) p.2.2.1)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact (layerProfiles_norm_le _ _ _ _ hq (sub_nonneg.mpr hs.2)).trans_lt hd
  have htVector : complexify (fun _ : Fin 1 => layerMiddleTime δ s) =
      (fun _ : Fin 1 => ((layerMiddleTime δ s : ℝ) : ℂ)) := rfl
  have hzVector : complexify (fun _ : Fin 1 => z + S.base.stateCenter) =
      (fun _ : Fin 1 => ((z + S.base.stateCenter : ℝ) : ℂ)) := rfl
  constructor
  · simpa only [layerMiddleBaseArgument, complexify_append, htVector, hzVector] using
      S.base.field_room _ _ _ ht hzc hηc
  · simpa only [layerMiddleArgument, complexify_append, htVector, hzVector] using
      S.larger_room _ _ _ _ _ ht hE hH hzc hηc

/-- The layer-vanishing identity holds for every independent time shift,
clock, state and ordinary parameter, without the physical clock tie.
Source: 10-terminal.tex:846–889; 07-regular.tex:68–81. -/
theorem layerMiddleField_zero_layers (S : LayerSpec) (q δ s z v : ℝ)
    (η : Space S.ordinaryDimension) :
    layerMiddleField S ((((q, 0, 0, v, η), δ), s, z - S.base.stateCenter)) =
      (1 - 2 * δ) * S.base.field.realValue
        (Fin.append (Fin.append (fun _ : Fin 1 => layerMiddleTime δ s) (fun _ : Fin 1 => z)) η) := by
  have he : layerProfiles S.left q s 0 = 0 := by ext j; simp [layerProfiles]
  have hd : layerProfiles S.right q (1 - s) 0 = 0 := by ext j; simp [layerProfiles]
  have htVector : complexify (fun _ : Fin 1 => layerMiddleTime δ s) =
      (fun _ : Fin 1 => ((layerMiddleTime δ s : ℝ) : ℂ)) := rfl
  have hzVector : complexify (fun _ : Fin 1 => z) = (fun _ : Fin 1 => (z : ℂ)) := rfl
  have hzero : S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append
      (fun _ : Fin 1 => layerMiddleTime δ s) 0) 0) (fun _ : Fin 1 => z)) η) = 0 := by
    change (S.field.value (complexify (Fin.append (Fin.append (Fin.append (Fin.append
      (fun _ : Fin 1 => layerMiddleTime δ s) 0) 0) (fun _ : Fin 1 => z)) η))).re = 0
    have heZero : complexify (0 : Space S.left.count) = 0 := by ext i; simp [complexify]
    have hdZero : complexify (0 : Space S.right.count) = 0 := by ext i; simp [complexify]
    simpa only [complexify_append, htVector, hzVector, heZero, hdZero, Complex.zero_re] using
      congrArg Complex.re (S.zero_layers ((layerMiddleTime δ s : ℝ) : ℂ) (z : ℂ) (complexify η))
  simp only [layerMiddleField, layerMiddleBaseArgument, layerMiddleArgument,
    he, hd, sub_add_cancel, hzero, mul_zero, add_zero]

end Hilbert16.RawPackets
