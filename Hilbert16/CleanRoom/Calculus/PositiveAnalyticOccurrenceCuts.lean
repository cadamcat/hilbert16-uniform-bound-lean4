import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedReply
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The finite cuts of the selected analytic occurrence -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ e, ZeroCoefficientData (A.core e)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}

/-- At the analytic output's transitions, keep its canonical children and
move the paid frame's background cuts to the output atlas.
Source: `03-separation.tex:91–98,132–147` and `04-calculus.tex:95–109,141–158,280–304`. -/
def analyticOccurrenceCuts (H : RegularOperation A B) (rm : Room A H.domain)
    (free : rm.free = C.freeDomain) (frame : FrameAtom C) {O Q S : PacketRequest m n k b}
    (frameCuts : WorkingCuts frame.core Q) (closed : ClosedDemands (core H rm) S)
    (transition : ∀ t ∈ S.transitions, t ∈ Q.transitions) :
    WorkingCuts (core H rm) (O.withItems S) := by
  let K := core H rm
  let backgroundCut (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
      (ht : t ∈ S.transitions) (matchAt : t.Matches sign j 0) :=
    moveCut (sameAtlas frame (analyticAtom H rm free)) (frameCuts.backgroundTruncation l sign j t
      (transition t ht) matchAt)
  have terms (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
      (ht : t ∈ S.transitions) (matchAt : t.Matches sign j 0) (c : ℝ)
      (held : c ∈ (backgroundCut l sign j t ht matchAt).terms) :
      c ∈ (sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).terms := by
    rw [((sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).exact_terms c)]
    refine ⟨(((backgroundCut l sign j t ht matchAt).exact_terms c).mp held).1, ?_⟩
    unfold backgroundCut at held
    rw [moveCut_terms] at held
    exact frameCuts.backgroundTruncation_terms l sign j t (transition t ht) matchAt c held
  exact
    { truncation := fun t _ => sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget
      truncation_terms := fun t _ c held =>
        (((sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget).exact_terms c).mp held).2
      child_use := fun t ht c held => closed.children.main t ht c held
      backgroundTruncation := backgroundCut
      backgroundTruncation_terms := fun l sign j t ht matchAt c held =>
        (((sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).exact_terms c).mp
          (terms l sign j t ht matchAt c held)).2
      background_child_use := fun l sign j t ht matchAt c held =>
        closed.children.background l sign j t ht matchAt c (terms l sign j t ht matchAt c held) }

/-- The output uses its canonical cuts and inherits the background cuts
of the paid frame. The closed request supplies all the retained child uses.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:95–109,141–158,280–304`. -/
theorem exists_analyticOccurrenceCuts (H : RegularOperation A B) (rm : Room A H.domain)
    (free : rm.free = C.freeDomain) (P : ListAnswers V Y G) (a : P.Answer) (frame : Fin v)
    (on : P.On a {frame}) (S : PacketRequest m n k b) (closed : ClosedDemands (core H rm) S)
    (paid : (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).Refines ((P.working a).member frame)) :
    ∃ (cuts : WorkingCuts (core H rm) ((P.working a).controls.withItems S))
      (frameTransition : ∀ t ∈ S.transitions, t ∈ ((P.working a).member frame).transitions),
      (∀ t ht, cuts.truncation t ht = sourcePrefixTruncation (core H rm).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, cuts.backgroundTruncation l sign j t ht matchAt =
        moveCut (sameAtlas (Y frame) (analyticAtom H rm free)) ((P.cuts a frame on).backgroundTruncation l sign j t
          (frameTransition t ht) matchAt) := by
  have service : S.Refines ((P.working a).member frame) :=
    (memberRequest_pays A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).refines.trans paid
  let frameTransition (t : TransitionRequest m) (ht : t ∈ S.transitions) :
      t ∈ ((P.working a).member frame).transitions := (refines_iff.mp service).2.transitions t ht
  exact ⟨analyticOccurrenceCuts H rm free (Y frame) (P.cuts a frame on) closed frameTransition,
    frameTransition, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

#print axioms analyticOccurrenceCuts
#print axioms exists_analyticOccurrenceCuts

end Hilbert16.CleanRoom.PositiveAnalytic
