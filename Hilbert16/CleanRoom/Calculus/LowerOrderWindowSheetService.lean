import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowLowerOrderCut
import Hilbert16.CleanRoom.Calculus.WindowSheetService
/-! # The short sheet at the working request

Reading the ordinary trial at a lower order keeps its graph points,
seam segments, and marked equation values. The earlier trial can
therefore pay the jets of a different scheduled calculation.
Source: `04-calculus.tex:42–77,795–855,889–1004`.
-/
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

end Hilbert16.CleanRoom.Series
