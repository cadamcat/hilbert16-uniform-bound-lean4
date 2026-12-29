import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.CleanRoom.FloorEligibility
/-! # The initial scalar and its retestable finite presentation

Fix the residuals, their monomial shifts and the primitive tables
at the same time as the scalar on its cofinal sequence.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:1038–1051`,
`11-counting.tex:838–894,911–925`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts Hilbert16.OneRateLayers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

namespace Joint

/-- Every eligible saturation tests exactly the same presentation. -/
def Accepts (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core)
    (flag : Tag = FlagLift F) (e : Presented Tag C) : Prop :=
  RealizesAt e.1 e.2 P.core ∧ EqOn P.value e.1.eval P.core.realDomain ∧
  (P.Positive → ∀ (S : FlagSaturation (packetOrdinaryFlag P.core A))
    (free : Fin k ↪o Fin S.freeCount),
    FloorPlan.eligible S free → Nonempty (Tested flag e S free))

end Joint

open Joint

/-- The initial free room and the estimates on a single datum of the
starting core. Source: `04-calculus.tex:46–84,110–122,223–241`,
`08-mixed.tex:1428–1534`. -/
structure UniformRootLaws (K : PacketCore Tag F n b) : Prop where
  forward : RootForwardFreeRoom K
  uniform : UniformDatumLaw K

/-- The selected flag chart and square sum come with the very
occurrences used for all subsequent primitive tests. -/
def RootCertificate (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) : Prop :=
  UniformRootLaws P.core ∧ ∃ (C : RealFlagCoordinates F n b) (s : ℕ → ℕ),
    FieldFlagIdentity P C ∧ StrictMono s ∧ (∀ q, A.point q = C.reference (s q)) ∧
    ∃ (frame : RootFrame C P.core)
      (r : ℕ) (f : Fin r → RootExpression C) (γ : Fin r → Option (Space m))
      (w : Occurrences Tag (RootExpression.assemble f γ)),
      Accepts P A frame.1 ⟨RootExpression.assemble f γ,w⟩

end Hilbert16.CleanRoom
