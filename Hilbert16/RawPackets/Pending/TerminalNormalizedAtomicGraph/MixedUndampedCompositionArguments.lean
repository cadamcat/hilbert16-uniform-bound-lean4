import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointValues
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Independent arguments for the ordinary endpoints and undamped middle -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedUndampedLeftArguments (A : ℝ) (x : Space a) : Space a :=
  mixedEndpointArguments C (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1)
    true x (C.layout x).2.2.2.2.1

def mixedUndampedCompositeArguments (A : ℝ) (L : BoundedAnalyticOperation a)
    (x : Space a) : MixedPoint S :=
  (mixedEquiv _ _ _).symm (mixedFiniteMiddleParameters S (C.layout x)
    (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1)
    (L.value (mixedUndampedLeftArguments C A x)))

variable {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

def mixedUndampedCompositeMiddle (U : MixedUndampedPreparedSource C V limit r rates)
    (L : BoundedAnalyticOperation a) (x : Space a) : ℝ :=
  U.source.room.kernel.transfer (mixedUndampedCompositeArguments (S := S) C U.cut L x)

def mixedUndampedRightArguments (U : MixedUndampedPreparedSource C V limit r rates)
    (L : BoundedAnalyticOperation a) (x : Space a) : Space a :=
  mixedEndpointArguments C (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1)
    false x (mixedUndampedCompositeMiddle C U L x)

def mixedUndampedCompositeTransfer (U : MixedUndampedPreparedSource C V limit r rates)
    (op : Bool → BoundedAnalyticOperation a) (x : Space a) : ℝ :=
  (op false).value (mixedUndampedRightArguments C U (op true) x)

/-- Reanchoring an endpoint is analytic for every independent analytic
incoming state and time fraction. No old endpoint admission is required.
Source: 10-terminal.tex:846–945,973–1029. -/
theorem mixed_endpoint_state_arguments_analytic (left : Bool) (x : Space a)
    {δ f : Space a → ℝ} (hδ : AnalyticAt ℝ δ x) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => mixedEndpointArguments C (δ y) left y (f y)) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hL := analyticAt_fst.comp hl
  have hW := (analyticAt_fst.comp analyticAt_snd).comp hl
  have he := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hη := (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd.comp analyticAt_snd)))).comp hl
  have hp (R : MixedRateList) (e : Space a → Space R.count) (he : AnalyticAt ℝ e x)
      (t : Space a → ℝ) (ht : AnalyticAt ℝ t x) :
      AnalyticAt ℝ (fun y => mixedFiniteProfiles R (C.layout y).1 (C.layout y).2.1 (t y) (e y)) x := by
    apply AnalyticAt.pi
    intro j
    exact mixedFiniteProfiles_coord_analytic R j hL hW ht
      (((ContinuousLinearMap.proj j : Space R.count →L[ℝ] ℝ).analyticAt _).comp he)
  apply (C.layout.symm.toContinuousLinearMap.analyticAt _).comp
  cases left
  · exact (hL.mul hδ).prod ((hW.mul hδ).prod
      ((hp S.left _ he _ (analyticAt_const.sub hδ)).prod
        ((hp S.right _ hd _ analyticAt_const).prod (hf.prod hη))))
  · exact (hL.mul hδ).prod ((hW.mul hδ).prod
      ((hp S.left _ he _ analyticAt_const).prod
        ((hp S.right _ hd _ (analyticAt_const.sub hδ)).prod (hf.prod hη))))

theorem mixed_reciprocal_cut_analytic (A : ℝ) (x : Space a) (hx : x ∈ K.domain) :
    AnalyticAt ℝ (fun y => mixedReciprocalCut A (C.layout y).1 (C.layout y).2.1) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  exact (analyticAt_const.div (analyticAt_fst.comp hl) ((C.admitted x).mp hx).1.ne').add
    (analyticAt_const.div ((analyticAt_fst.comp analyticAt_snd).comp hl) ((C.admitted x).mp hx).2.1.ne')

theorem mixedUndampedLeftArguments_analytic (A : ℝ) (x : Space a) (hx : x ∈ K.domain) :
    AnalyticAt ℝ (mixedUndampedLeftArguments C A) x :=
  mixed_endpoint_state_arguments_analytic C true x (mixed_reciprocal_cut_analytic C A x hx)
    ((analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp analyticAt_snd)))).comp (C.layout.toContinuousLinearMap.analyticAt x))

/-- The middle formula uses the first ordinary value as its incoming
state, with every old profile and parameter still independent.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedUndampedCompositeArguments_analytic (A : ℝ) (L : BoundedAnalyticOperation a)
    (x : Space a) (hx : x ∈ K.domain)
    (hb : mixedUndampedLeftArguments C A x ∈ ball L.center L.radius) :
    AnalyticAt ℝ (mixedUndampedCompositeArguments (S := S) C A L) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hL := analyticAt_fst.comp hl
  have hW := (analyticAt_fst.comp analyticAt_snd).comp hl
  have he := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hη := (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd.comp analyticAt_snd)))).comp hl
  have hδ := mixed_reciprocal_cut_analytic C A x hx
  have hv := (L.analytic _ (ball_subset_ball (by linarith [L.radius_positive]) hb)).comp
    (mixedUndampedLeftArguments_analytic C A x hx)
  have hp (R : MixedRateList) (e : Space a → Space R.count) (he : AnalyticAt ℝ e x) :
      AnalyticAt ℝ (fun y => mixedFiniteProfiles R (C.layout y).1 (C.layout y).2.1
        (mixedReciprocalCut A (C.layout y).1 (C.layout y).2.1) (e y)) x := by
    apply AnalyticAt.pi
    intro j
    exact mixedFiniteProfiles_coord_analytic R j hL hW hδ
      (((ContinuousLinearMap.proj j : Space R.count →L[ℝ] ℝ).analyticAt _).comp he)
  exact ((mixedEquiv _ _ _).symm.toContinuousLinearMap.analyticAt _).comp
    ((hL.mul (analyticAt_const.sub (analyticAt_const.mul hδ))).prod
      ((hW.mul (analyticAt_const.sub (analyticAt_const.mul hδ))).prod
        ((hp S.left _ he).prod ((hp S.right _ hd).prod (hv.prod hη)))))

end Hilbert16.RawPackets
