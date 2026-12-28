import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowLowerOrderCut
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The short sheet at the working request

Reading the ordinary trial at a lower order keeps its graph points,
seam segments, and marked equation values. The earlier trial can
therefore pay the jets of a different scheduled calculation.
Source: `04-calculus.tex:42–77,795–855,889–1004`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {Q : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b Q ι}
  {W high : PacketRequest m (n + q) k (Fin.append b u)} {N : ℕ}

/-- The selected graph and all its sheet and segment evaluations are
unchanged when the trial is read at the lower working orders. -/
def WindowSheetService.atLowerOrderCut (Y : WindowSheetService G V mark branch J ρ high A N)
    (fit : W.Refines high) (angles : high.maximumJoinEpsilon = W.maximumJoinEpsilon)
    (paid : W.taylorOrder ≤ high.jetOrder)
    (late : ∀ i, (Y.serving.actual.test i).workingAnchor - W.backstep < (Y.trials.point i).re) :
    WindowSheetService G V mark branch J ρ W A N :=
  { Y with serving := Y.serving.atLowerOrderCut fit angles paid late }

/-- Its actual reading tests are the literal restrictions. -/
theorem WindowSheetService.atLowerOrderCut_test (Y : WindowSheetService G V mark branch J ρ high A N)
    (fit : W.Refines high) (angles : high.maximumJoinEpsilon = W.maximumJoinEpsilon)
    (paid : W.taylorOrder ≤ high.jetOrder)
    (late : ∀ i, (Y.serving.actual.test i).workingAnchor - W.backstep < (Y.trials.point i).re) (i : Y.Index) :
    (Y.atLowerOrderCut fit angles paid late).serving.actual.test i = (Y.serving.actual.test i).weaken fit := rfl

/-- Lowering both readings to the same working request gives the literal
restriction of the earlier trial and its original threshold. -/
theorem WindowSheetService.atLowerOrderCut_literally_of_earlier
    {earlier : PacketRequest m (n + q) k (Fin.append b u)} (Y : WindowSheetService G V mark branch J ρ high A N)
    {Q' : PacketRequest m n k b} {B' : ControlledPacketTests F b Q' Y.Index}
    {near : Set (ComplexSpace (n + q))} {order : ℕ} {Z : WindowFrameTrials V.chart near order B'}
    (long : WindowFrameServing V.chart V.mark V.power earlier Z)
    (fitHigh : high.Refines earlier) (same : ∀ i, Y.serving.actual.test i = (long.actual.test i).weaken fitHigh)
    (threshold : Y.serving.actual.threshold = long.actual.threshold)
    (fit : W.Refines high) (angles : high.maximumJoinEpsilon = W.maximumJoinEpsilon)
    (paid : W.taylorOrder ≤ high.jetOrder)
    (late : ∀ i, (Y.serving.actual.test i).workingAnchor - W.backstep < (Y.trials.point i).re) :
    (∀ i, (Y.atLowerOrderCut fit angles paid late).serving.actual.test i =
      (long.actual.test i).weaken (fit.trans fitHigh)) ∧
    (Y.atLowerOrderCut fit angles paid late).serving.actual.threshold = long.actual.threshold := by
  refine ⟨fun i => ?_, threshold⟩
  exact (congrArg (fun T => T.weaken fit) (same i)).trans
    ((long.actual.test i).weaken_trans fit fitHigh)

#print axioms WindowSheetService.atLowerOrderCut_literally_of_earlier
#print axioms WindowSheetService.atLowerOrderCut
#print axioms WindowSheetService.atLowerOrderCut_test

end Hilbert16.CleanRoom.Series
