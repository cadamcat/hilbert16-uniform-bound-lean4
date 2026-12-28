import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.MatchedCutWidth
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetainedStageOnCut
import Hilbert16.CleanRoom.Tools.RetestedBackgroundCut
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RetestedLogSensitivity
import Hilbert16.CleanRoom.Tools.RetestedResidualChain
import Hilbert16.FlagSequences.ExponentTransport
/-! # The initial promotion tests on the selected common product

The matched product gives the fixed-radius absence of bounded
background edges. The selected clock then carries the chain,
the direct sensitivity, and the feedback sensitivity on that same
product. Source: `05-elimination.tex:103–175,495–526,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I J U V : Endpoint source} {g : Retention U V} {s : ℕ → ℕ}

theorem dependent_on_frame (frame : I.frame = U.frame) {i : Fin I.m}
    (dep : i ∉ range I.F.freeNode) :
    Fin.cast (congrArg (fun t : Σ m k : ℕ, FlagSignature m k => t.1) frame) i ∉ range U.F.freeNode := by
  rcases I with ⟨TI,MI,KI,NI,dI,FI,bI,YI,BI,HI⟩
  rcases U with ⟨TU,MU,KU,NU,dU,FU,bU,YU,BU,HU⟩
  change (⟨MI,KI,FI⟩ : Σ m k : ℕ, FlagSignature m k) = ⟨MU,KU,FU⟩ at frame
  cases frame
  rintro ⟨j, h⟩
  exact dep ⟨j, Fin.ext (congrArg Fin.val h)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The selected common room supports the original initial tests
at the retained input positions, on the reached cut endpoint. -/
theorem MatchesAlongFree.initial_promotion_tests_on_cut
    (cmp : g.MatchesAlongFree) (same : g.SameStage s)
    (r : Retention X I) (q : Retention I J)
    (oldFrame : I.frame = U.frame) (newFrame : J.frame = V.frame)
    (sameNode : HEq g.node q.node) (sameFree : HEq g.free q.free)
    {l L : ℕ} {v : Promotion l I.m I.k} {v' : Promotion L J.m J.k}
    (placed : v.retains v' q.free) (exponent : v'.exponent = extendScaleCoefficient q.node v.exponent)
    (w : StageWidth U) (regular : w.Regular U) (ξ z : Fin (U.n+U.k)) {α : ℝ}
    (chain : ResidualChain v r U w ξ True) (sens : LogSensitivity U w ξ z α) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (O : Set (Space V.n)) (F : Set (Space V.k))
      (cut : Stage.cuttable V.slots O F) (keep : ∀ a, V.anchors.point (t a) ∈ productSet O F),
      let W := (V.selectedCut ht cut keep).endpoint
      let g' := g.readingCut ht cut keep
      g'.SameStage (s ∘ t) ∧ (g'.raiseWidth w).Regular W ∧
        ResidualChain v' (r.compose q) W (g'.raiseWidth w) (g'.position ξ) True ∧
        LogSensitivity W (g'.raiseWidth w) (g'.position ξ) (g'.position z) α := by
  obtain ⟨t,ht,O,F,cut,keep,absent⟩ := cmp.background_cut same
  let W := (V.selectedCut ht cut keep).endpoint
  let g' := g.readingCut ht cut keep
  have clock : g'.SameStage (s ∘ t) := same.readingCut ht cut keep
  have frame : V.frame = W.frame := rfl
  have node : HEq g'.node q.node := sameNode
  have free : HEq g'.free q.free := sameFree
  refine ⟨t,ht,O,F,cut,keep,clock,clock.raise_width_regular w regular,?_,
    clock.raise_width_sensitivity w sens⟩
  refine g'.reindexed_residual_chain_on_frames q oldFrame (newFrame.trans frame) node free placed
    exponent clock r w ξ chain ?_
  intro _ j _ k used
  exact absent _ (dependent_on_frame oldFrame used.1) ξ

#print axioms dependent_on_frame
#print axioms MatchesAlongFree.initial_promotion_tests_on_cut

end Hilbert16.CleanRoom.Retention
