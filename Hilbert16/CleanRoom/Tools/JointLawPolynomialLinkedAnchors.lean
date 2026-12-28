import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Tools.JointLawContextLowerTaylor
import Hilbert16.CleanRoom.Tools.JointLawContextRoomConstant
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialNumericalAnchors
import Hilbert16.CleanRoom.Tools.JointLawProfiledAnchorTaylor
/-! # The polynomial anchor states with their native context histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {D : DatumFamily Y}
  {X : PacketTuple C s} {p : PacketPolynomial s} {context : Fin t} {input : Fin s → Fin t}
  {R W : PacketRequest m n k b} {names : List (RateExpression m)}

private theorem polynomialStateOnContext_of_heq {K : PacketCore Tag F n b}
    {H : PacketPathState K} {U V : PacketRequest m n k b}
    {T : PacketTest F n b U} {S : PacketTest F n b V} {old new : Bool → Fin m → Tag}
    (request : U = V) (test : HEq T S) (lifts : old = new)
    (read : PolynomialStateOnContext H S new) : PolynomialStateOnContext H T old := by
  subst V
  cases eq_of_heq test
  cases lifts
  exact read

end Hilbert16.CleanRoom.JointGrowth
