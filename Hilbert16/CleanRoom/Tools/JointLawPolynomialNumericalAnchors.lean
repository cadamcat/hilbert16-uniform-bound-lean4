import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAnchorReplies
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.RawPackets.Pending.FrameAtomFlagSeed
/-! # The polynomial anchor family on selected numerical tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus Hilbert16.CleanRoom.RateFamilyPreparation
variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {D : DatumFamily Y}
  {R W : PacketRequest m n k b}

/-- The selected polynomial anchor reads the context's retained band
lifts, angles and good contours. Later requests continue these same
geometric choices on their original path.
Source: 03-separation.tex:91–112,142–147,191–204,1211–1287; 04-calculus.tex:95–127. -/
structure PolynomialAnchorDeterminations {K : PacketCore Tag F n b} {R' : PacketRequest m n k b}
    {Tctx : PacketTargets C R} {T : PacketTargets K R'} {names names' : List (RateExpression m)}
    (I : IndependentAnchorTests Tctx names) (J : IndependentAnchorTests T names') (N : ℕ) : Prop where
  lifts : ∀ q, (J.evaluation q).lift = (I.evaluation (q + N)).lift
  angles : ∀ q j, (J.family.test q).geometry.epsilon j = (I.family.test (q + N)).geometry.epsilon j
  good : ∀ q sign j u, (J.family.test q).geometry.commonStart < u →
    (I.family.test (q + N)).geometry.commonStart < u →
    ((J.family.test q).geometry.room sign j).good u = ((I.family.test (q + N)).geometry.room sign j).good u

end Hilbert16.CleanRoom.JointGrowth
