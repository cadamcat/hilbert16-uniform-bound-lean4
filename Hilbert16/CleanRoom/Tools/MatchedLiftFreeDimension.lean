import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.MatchedStructuralDimensions
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The dimension of a lift without additional independent free inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U V : Endpoint source}

namespace Endpoint

theorem FieldsAt.freeCount_eq {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
    (h : U.FieldsAt V x t) : U.k=V.k := by
  obtain ⟨B',H',rfl,_,_,_⟩ := h
  rfl

theorem SelectedFields.freeCount_eq {t : ℕ → ℕ} (h : U.SelectedFields V t) :
    U.k=V.k := by
  obtain ⟨B',H',rfl,_,_,_⟩ := h
  rfl

end Endpoint

namespace Retention

theorem free_eq_of_surjective (g : Retention X I) (surj : Function.Surjective g.free) :
    X.k=I.k := by
  simpa only [Fintype.card_fin] using
    Fintype.card_congr (Equiv.ofBijective g.free ⟨g.free.injective,surj⟩)

theorem free_surjective_of_eq (g : Retention X I) (eq : X.k=I.k) :
    Function.Surjective g.free :=
  ((Fintype.bijective_iff_injective_and_card g.free).mpr
    ⟨g.free.injective,by simpa only [Fintype.card_fin] using eq⟩).2

end Retention

namespace LiftRequest

variable {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

/-- Restoring the transverse ordinary coordinate adds no new
free variable, so the center's unchanged free count also holds
for the ambient request. -/
theorem free_surjective_of_center (surj : Function.Surjective C.retention.free) :
    Function.Surjective R.retention.free :=
  R.retention.free_surjective_of_eq
    (R.center.2.1.trans ((C.retention.free_eq_of_surjective surj).trans R.augmented.2.1.symm))

theorem dimension_of_center_free_surjective {S : Segment X I E} (M : Layout S 0 r')
    (chron : R.Chronological S) (surj : Function.Surjective C.retention.free) :
    E.n=X.n := by
  have eq : X.k=I.k := R.retention.free_eq_of_surjective (R.free_surjective_of_center surj)
  exact (M.ordinary_dimension_le.2).mpr (S.sameFree.symm.trans eq.symm)

end LiftRequest

#print axioms Endpoint.FieldsAt.freeCount_eq
#print axioms Endpoint.SelectedFields.freeCount_eq
#print axioms LiftRequest.dimension_of_center_free_surjective

end Hilbert16.CleanRoom
