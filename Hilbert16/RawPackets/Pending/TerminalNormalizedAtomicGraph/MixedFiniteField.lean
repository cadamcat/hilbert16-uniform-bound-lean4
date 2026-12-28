import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.StableRealField
/-! # Analytic independent mixed fields through zero-length corners -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

abbrev MixedFiniteParameters (S : MixedSpec) :=
  MixedArguments S.left.count S.right.count S.ordinaryDimension

abbrev MixedFinitePoint (S : MixedSpec) := MixedFiniteParameters S × ℝ × ℝ

def mixedFiniteArgument (S : MixedSpec) (w : MixedFinitePoint S) :
    Space (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append
    (mixedFiniteProfiles S.left w.1.1 w.1.2.1 w.2.1 w.1.2.2.1)
    (mixedFiniteProfiles S.right w.1.1 w.1.2.1 (1 - w.2.1) w.1.2.2.2.1))
    (fun _ : Fin 1 => w.2.2 + S.stateCenter)) w.1.2.2.2.2.2

def mixedFiniteDomain (S : MixedSpec) : Set (MixedFinitePoint S) :=
  {w | complexify (mixedFiniteArgument S w) ∈ S.field.domain}

def mixedFiniteField (S : MixedSpec) (w : MixedFinitePoint S) : ℝ :=
  (if S.damped then -w.1.2.1 * (w.2.2 + S.stateCenter) else 0) +
    w.1.1 * S.field.realValue (mixedFiniteArgument S w)

theorem mixedFiniteArgument_analytic (S : MixedSpec) (w : MixedFinitePoint S) :
    AnalyticAt ℝ (mixedFiniteArgument S) w := by
  have hL : AnalyticAt ℝ (fun w : MixedFinitePoint S => w.1.1) w :=
    analyticAt_fst.comp analyticAt_fst
  have hW : AnalyticAt ℝ (fun w : MixedFinitePoint S => w.1.2.1) w :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have ht : AnalyticAt ℝ (fun w : MixedFinitePoint S => w.2.1) w :=
    analyticAt_fst.comp analyticAt_snd
  have he : AnalyticAt ℝ (fun w : MixedFinitePoint S => w.1.2.2.1) w :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
  have hd : AnalyticAt ℝ (fun w : MixedFinitePoint S => w.1.2.2.2.1) w :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)))
  have hη : AnalyticAt ℝ (fun w : MixedFinitePoint S => w.1.2.2.2.2.2) w :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp analyticAt_fst))))
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [mixedFiniteArgument, Fin.append_left, mixedFiniteProfiles]
        exact mixedFiniteProfiles_coord_analytic S.left j hL hW ht
          (((ContinuousLinearMap.proj j : Space S.left.count →L[ℝ] ℝ).analyticAt _).comp he)
      · simp only [mixedFiniteArgument, Fin.append_left, Fin.append_right, mixedFiniteProfiles]
        exact mixedFiniteProfiles_coord_analytic S.right j hL hW (analyticAt_const.sub ht)
          (((ContinuousLinearMap.proj j : Space S.right.count →L[ℝ] ℝ).analyticAt _).comp hd)
    · simp only [mixedFiniteArgument, Fin.append_left, Fin.append_right]
      exact (analyticAt_snd.comp analyticAt_snd).add analyticAt_const
  · simp only [mixedFiniteArgument, Fin.append_right]
    exact ((ContinuousLinearMap.proj j : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp hη

theorem mixedFiniteDomain_open (S : MixedSpec) : IsOpen (mixedFiniteDomain S) :=
  S.field.domain_open.preimage ((complexifyLinear _).continuous.comp
    (continuous_iff_continuousAt.mpr fun w => (mixedFiniteArgument_analytic S w).continuousAt))

theorem mixedFiniteField_analytic (S : MixedSpec) :
    AnalyticOnNhd ℝ (mixedFiniteField S) (mixedFiniteDomain S) := by
  intro w hw
  have hL : AnalyticAt ℝ (fun w : MixedFinitePoint S => w.1.1) w :=
    analyticAt_fst.comp analyticAt_fst
  have hW : AnalyticAt ℝ (fun w : MixedFinitePoint S => w.1.2.1) w :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have hz : AnalyticAt ℝ (fun w : MixedFinitePoint S => w.2.2 + S.stateCenter) w :=
    (analyticAt_snd.comp analyticAt_snd).add analyticAt_const
  have hg := (bounded_field_real_analytic S.field _ hw).comp (mixedFiniteArgument_analytic S w)
  unfold mixedFiniteField
  split_ifs
  · exact (hW.neg.mul hz).add (hL.mul hg)
  · exact analyticAt_const.add (hL.mul hg)

/-- Closed affine-rate faces retain the original independent analytic
field room. The state is centered without changing the original field.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029. -/
theorem mixedFiniteField_room (S : MixedSpec) (p : MixedFiniteParameters S) (t z : ℝ)
    (hleft : ∀ j, 0 ≤ (S.left.intercept j : ℝ) * p.1 + (S.left.slope j : ℝ) * p.2.1)
    (hright : ∀ j, 0 ≤ (S.right.intercept j : ℝ) * p.1 + (S.right.slope j : ℝ) * p.2.1)
    (he : ‖p.2.2.1‖ < S.profileRadius) (hd : ‖p.2.2.2.1‖ < S.profileRadius)
    (hη : ‖p.2.2.2.2.2 - S.parameterCenter‖ < S.parameterRadius)
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : |z| < S.stateRadius) :
    (p, t, z) ∈ mixedFiniteDomain S := by
  have hE : ‖complexify (mixedFiniteProfiles S.left p.1 p.2.1 t p.2.2.1)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact (mixedFiniteProfiles_norm_le _ _ _ _ _ hleft ht.1).trans_lt he
  have hH : ‖complexify (mixedFiniteProfiles S.right p.1 p.2.1 (1 - t) p.2.2.2.1)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact (mixedFiniteProfiles_norm_le _ _ _ _ _ hright (sub_nonneg.mpr ht.2)).trans_lt hd
  have hzC : ‖((z + S.stateCenter : ℝ) : ℂ) - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    simpa only [← Complex.ofReal_sub, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] using hz
  have hηC : ‖complexify p.2.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := by
    rwa [Hilbert16.TerminalModels.norm_complexify_sub]
  have hstate : complexify (fun _ : Fin 1 => z + S.stateCenter) =
      (fun _ : Fin 1 => ((z + S.stateCenter : ℝ) : ℂ)) := rfl
  change complexify (mixedFiniteArgument S (p, t, z)) ∈ S.field.domain
  simpa only [mixedFiniteArgument, complexify_append, hstate] using
    S.larger_room _ _ _ _ hE hH hzC hηC

end Hilbert16.RawPackets
