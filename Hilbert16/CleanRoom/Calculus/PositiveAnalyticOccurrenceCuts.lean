import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRuleReply
import Hilbert16.CleanRoom.Calculus.PreparedBefore
/-! # The finite cuts of the selected analytic occurrence -/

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

end Hilbert16.CleanRoom.PositiveAnalytic
