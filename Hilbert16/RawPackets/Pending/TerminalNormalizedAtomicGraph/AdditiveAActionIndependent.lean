import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionRoom
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.StableRealField
/-! # Independent analytic rooms for the exact damped action field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def additiveAActionSourceArgument (S : AdditiveASpec)
    (w : Space S.ordinaryDimension × Space S.slow.count × ℝ) :
    Space (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append w.2.1 (fun _ : Fin 1 => w.2.2)) w.1

theorem additiveAActionSourceArgument_analytic (S : AdditiveASpec)
    (w : Space S.ordinaryDimension × Space S.slow.count × ℝ) :
    AnalyticAt ℝ (additiveAActionSourceArgument S) w := by
  have hχ : AnalyticAt ℝ (fun w : Space S.ordinaryDimension × Space S.slow.count × ℝ => w.2.1) w :=
    analyticAt_fst.comp analyticAt_snd
  have hz : AnalyticAt ℝ (fun w : Space S.ordinaryDimension × Space S.slow.count × ℝ => w.2.2) w :=
    analyticAt_snd.comp analyticAt_snd
  have hη : AnalyticAt ℝ (fun w : Space S.ordinaryDimension × Space S.slow.count × ℝ => w.1) w :=
    analyticAt_fst
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [additiveAActionSourceArgument, Fin.append_left]
      exact ((ContinuousLinearMap.proj j : Space S.slow.count →L[ℝ] ℝ).analyticAt _).comp hχ
    · simp only [additiveAActionSourceArgument, Fin.append_left, Fin.append_right]
      exact hz
  · simp only [additiveAActionSourceArgument, Fin.append_right]
    exact ((ContinuousLinearMap.proj j : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp hη

def additiveAActionSourceDomain (S : AdditiveASpec) :
    Set (Space S.ordinaryDimension × Space S.slow.count × ℝ) :=
  {w | complexify (additiveAActionSourceArgument S w) ∈ S.field.domain}

theorem additiveAActionSourceDomain_open (S : AdditiveASpec) :
    IsOpen (additiveAActionSourceDomain S) := by
  exact S.field.domain_open.preimage (continuous_iff_continuousAt.mpr fun w =>
    (((complexifyLinear _).analyticAt _).comp (additiveAActionSourceArgument_analytic S w)).continuousAt)

theorem additiveAActionRemainder_analytic (S : AdditiveASpec) :
    AnalyticOnNhd ℝ (additiveAActionRemainder S) (additiveAActionSourceDomain S) := by
  intro w hw
  exact (bounded_field_real_analytic S.field _ hw).comp (additiveAActionSourceArgument_analytic S w)

/-- All action clocks, ratios, amplitudes and ordinary field coordinates
are independent throughout this open domain. -/
def additiveAActionIndependentDomain (S : AdditiveASpec) :
    Set (Space (S.ordinaryDimension + S.slow.count + 3) × ℝ × Space 1) :=
  actionFieldDomain (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
    (additiveAActionSourceDomain S) S.stateRadius

theorem additiveAActionIndependentDomain_open (S : AdditiveASpec) :
    IsOpen (additiveAActionIndependentDomain S) :=
  actionFieldDomain_open _ _ _ (additiveAActionSourceDomain_open S) _

/-- The exact old normalization has analytic dependence on every new
independent argument before any physical graph substitution.
Source: 10-terminal.tex:333–347,890–945. -/
theorem additiveAActionIndependentField_analytic (S : AdditiveASpec) :
    AnalyticOnNhd ℝ (additiveAActionIndependentField S) (additiveAActionIndependentDomain S) :=
  analyticOnNhd_actionNormalizedField _ _ _ _ _ (additiveAActionRemainder_analytic S) _

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAActionParameters_analytic :
    AnalyticOnNhd ℝ (additiveAActionParameters C) K.domain := by
  intro x hx
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have hQ := analyticAt_fst.comp (analyticAt_snd.comp hl)
  have ht := analyticAt_snd.comp (analyticAt_snd.comp hl)
  have hδ := analyticAt_fst.comp ht
  have hχ := analyticAt_fst.comp (analyticAt_snd.comp ht)
  have hη := analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp ht))
  have hT : AnalyticAt ℝ (additiveAActionLength C) x := hQ.sub hq
  have hM := hT.div hq (additiveAAction_admitted C hx).1.ne'
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [additiveAActionParameters, actionParameter, Fin.append_left]
      exact ((ContinuousLinearMap.proj i : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp hη
    · simp only [additiveAActionParameters, actionParameter, Fin.append_left, Fin.append_right]
      exact ((ContinuousLinearMap.proj i : Space S.slow.count →L[ℝ] ℝ).analyticAt _).comp hχ
  · simp only [additiveAActionParameters, actionParameter, Fin.append_right]
    fin_cases i
    · exact hδ
    · exact hM
    · exact hT

/-- The original retained working margin admits the whole actual normalized
trajectory inside this SAME open independent analytic domain.
Source: 10-terminal.tex:973–1029. -/
theorem additiveAActionIndependentDomain_original
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (additiveAActionParameters C x, s, fun _ => additiveAActionState C x s) ∈
      additiveAActionIndependentDomain S := by
  have h := additiveAAction_admitted C hx
  have hparams := (C.admitted x).mp hx
  obtain ⟨ρ, r, _, hρS, _, hrS, hb⟩ := additiveAAction_working_room C working
  have hprofile := (hb x hx s hs).1
  have hstate := (hb x hx s hs).2
  have htime : actionTimeArgument (additiveAActionReverse S)
      (additiveAActionParameters C x, s, fun _ => additiveAActionState C x s) ∈
        boundedActionProfileDomain := by
    simpa only [actionTimeArgument, additiveAActionParameters, actionControl_parameter,
      Matrix.cons_val_zero, Matrix.cons_val_one] using
      boundedActionProfileDomain_physical _ _ _ h.2.1 (div_nonneg h.2.2.le h.1.le)
        (actionClock_mem (additiveAActionReverse S) hs)
  refine ⟨⟨htime, ?_⟩, hstate.trans_lt hrS⟩
  change complexify (additiveAActionSourceArgument S (actionProfileArgument
    (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (additiveAActionParameters C x, s, fun _ => additiveAActionState C x s))) ∈ S.field.domain
  simp only [additiveAActionSourceArgument, actionProfileArgument, additiveAActionParameters,
    actionOrdinary_parameter]
  change complexify (Fin.append (Fin.append
    (actionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (additiveAActionParameters C x, s, fun _ => additiveAActionState C x s))
      (fun _ : Fin 1 => additiveAActionState C x s)) (C.layout x).2.2.2.2.2) ∈ S.field.domain
  rw [Hilbert16.TerminalAnnuli.complexify_append, Hilbert16.TerminalAnnuli.complexify_append]
  apply S.larger_room
  · simpa only [norm_complexify] using hprofile.trans_lt hρS
  · change ‖(additiveAActionState C x s : ℂ)‖ < S.stateRadius
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hstate.trans_lt hrS
  · rw [norm_complexify_sub]
    have hη : ‖(C.layout x).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := hparams.2.2.2.2.2
    exact hη.trans C.parameterSlack_small

end Hilbert16.RawPackets
