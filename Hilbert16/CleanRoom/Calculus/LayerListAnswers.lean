import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.CleanRoom.Calculus.CutoffCrossLoss
import Hilbert16.CleanRoom.Calculus.PlannedRoomFits
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.LayerPlanLaws
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Calculus.LayerListLaw
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Calculus.WeakenSame
/-! # The one-member list of a layer jet

The plans of a layer jet, planned again on fitted rooms, answer the lists of its repetitions: every ready column of the
jet is safe, its plans read no angle, side weight or backstep of the request before the ceiling, their jet order is that
of the request and their Taylor order that of the request or one, and they name the domains their request names. Over a
served chart of the layer core with a room service, read at the marks, with terminal marks free, pruned at its zero
prefixes and with a regime, the one-member list of the layer jet, with the jet as its frame, has the law of a list: its
coherence order is zero and its answers are the planned ones.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,407–429,494–537`;
`07-regular.tex:433–641`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b}

/-- The plan of a layer jet names the domains its request names. -/
theorem layerRequestPlan_requirements {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (Q : PacketRequest m n k b) :
    ((layerDispersal X C hC A word).plan Q).working.ordinaryDomainRequirements = Q.ordinaryDomainRequirements :=
  rfl

end Hilbert16.CleanRoom.JointGrowth
