import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedScalarPlanRoom
import Hilbert16.CleanRoom.Calculus.ReservedWindowPhaseSelection
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Prepared scalar histories on a fitted list plan -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

set_option maxHeartbeats 3000000 in
/-- Use the scalar of the selected list on its actual fitted plans.
Fitting the ordinary room preserves its selected cuts and reserve.
Restricting to the already reserved phase word and the service ceiling
keeps those same plans. Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:42–77,223–241,280–304`. -/
theorem PreparedListAnswers.exists_windowScalar_onFittedPlan_keepsAnswers
    (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (service : RoomService V near) (base : PacketData (L e).core)
    (original : PacketRequest m n k b → (S.scalar shape (X := V.carrier) rfl e).Answer)
    (paid : ∀ R, PaysFiniteRequest R ((S.scalar shape (X := V.carrier) rfl e).working (original R)))
    (small : ∀ R, (base.plan R).working.ordinary.smaller ⊆
      ((S.scalar shape (X := V.carrier) rfl e).working (original R)).ordinary.smaller)
    (large : ∀ R, (base.plan R).working.ordinary.larger ⊆
      ((S.scalar shape (X := V.carrier) rfl e).working (original R)).ordinary.larger)
    (planEq : ∀ R,
      let P := S.scalar shape (X := V.carrier) rfl e
      let W := P.working (original R)
      let fit := refines_requestWithRoom W.refines_refl W.ordinary (base.plan R).working.ordinary (small R) (large R)
      (base.plan R) = { (P.cuts (original R)).plan (paid R) with
        working := W.withRoom (base.plan R).working.ordinary
        refines := (paid R).refines.trans fit })
    (inside : ∀ R, (base.plan R).working.ordinary.larger ⊆ near)
    (order : ∀ R, 10 ≤ (base.plan R).working.taylorOrder)
    (ceiling : ∀ R j, (base.plan R).working.maximumJoinEpsilon j ≤ service.ceiling 0 j)
    (phase : ∀ R, [] ∈ (base.plan R).working.derivatives) :
    ∃ (P : PreparedScalarAnswers V.carrier (L e).core (G e))
      (first : PacketRequest m n k b → P.Answer) (payment : ∀ R, PaysFiniteRequest R (P.working (first R))),
        P = (((S.scalar shape (X := V.carrier) rfl e).below (service.ceiling 0)).withReservedPhaseWord) ∧
        (∀ R, (base.plan R) = (P.cuts (first R)).plan (payment R)) ∧
        (∀ R, P.reserve (first R) = (S.scalar shape (X := V.carrier) rfl e).reserve (original R)) ∧
        (∀ R, (P.working (first R)).retainedJoins = R.retainedJoins) ∧
        (∀ R, (P.working (first R)).ordinary.larger ⊆ near) ∧
        (∀ R, 10 ≤ (P.working (first R)).taylorOrder) ∧
        (∀ a, service.Below (P.admission a)) ∧ ∀ a, [] ∈ (P.working a).derivatives := by
  classical
  let scalar := S.scalar shape (X := V.carrier) rfl e
  have fit (R : PacketRequest m n k b) : ∃ (selected : scalar.Answer)
      (pays : PaysFiniteRequest R (scalar.working selected)),
        (scalar.cuts selected).plan pays = base.plan R ∧
        scalar.reserve selected = scalar.reserve (original R) := by
    obtain ⟨selected, pays, _, reserve, exactPlan⟩ :=
      S.scalar_plan_onRoom shape e (original R) (base.plan R).working.ordinary
        (small R) (large R) (paid R)
    exact ⟨selected, pays, exactPlan.trans (planEq R).symm, reserve⟩
  choose selected pays exactPlan reserve using fit
  have same (R : PacketRequest m n k b) : scalar.working (selected R) = (base.plan R).working :=
    congrArg (fun plan : PlannedPacketRequest (L e).core R => plan.working) (exactPlan R)
  let bounded := scalar.below (service.ceiling 0)
  let P := bounded.withReservedPhaseWord
  let first (R : PacketRequest m n k b) : P.Answer := ⟨⟨selected R, (same R).symm ▸ ceiling R⟩, (same R).symm ▸ phase R⟩
  have read (R : PacketRequest m n k b) : P.working (first R) = (base.plan R).working := same R
  refine ⟨P, first, pays, rfl, fun R => (exactPlan R).symm, reserve, ?_, ?_, ?_, ?_, fun a => a.property⟩
  · intro R
    rw [read R]
    exact base.availability.initial_joins R
  · intro R
    rw [read R]
    exact inside R
  · intro R
    rw [read R]
    exact order R
  · intro a
    refine ⟨max (P.working a).jetOrder (P.working a).taylorOrder, le_max_left _ _, le_max_right _ _, ?_⟩
    exact a.val.property

/-- Realize the fitted first answers and their selected reserves. -/
theorem PreparedListAnswers.exists_windowScalar_onFittedPlan
    (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (service : RoomService V near) (base : PacketData (L e).core)
    (original : PacketRequest m n k b → (S.scalar shape (X := V.carrier) rfl e).Answer)
    (paid : ∀ R, PaysFiniteRequest R ((S.scalar shape (X := V.carrier) rfl e).working (original R)))
    (small : ∀ R, (base.plan R).working.ordinary.smaller ⊆
      ((S.scalar shape (X := V.carrier) rfl e).working (original R)).ordinary.smaller)
    (large : ∀ R, (base.plan R).working.ordinary.larger ⊆
      ((S.scalar shape (X := V.carrier) rfl e).working (original R)).ordinary.larger)
    (planEq : ∀ R,
      let P := S.scalar shape (X := V.carrier) rfl e
      let W := P.working (original R)
      let fit := refines_requestWithRoom W.refines_refl W.ordinary (base.plan R).working.ordinary (small R) (large R)
      (base.plan R) = { (P.cuts (original R)).plan (paid R) with
        working := W.withRoom (base.plan R).working.ordinary
        refines := (paid R).refines.trans fit })
    (inside : ∀ R, (base.plan R).working.ordinary.larger ⊆ near)
    (order : ∀ R, 10 ≤ (base.plan R).working.taylorOrder)
    (ceiling : ∀ R j, (base.plan R).working.maximumJoinEpsilon j ≤ service.ceiling 0 j)
    (phase : ∀ R, [] ∈ (base.plan R).working.derivatives) :
    ∃ (P : PreparedScalarAnswers V.carrier (L e).core (G e))
      (first : PacketRequest m n k b → P.Answer) (payment : ∀ R, PaysFiniteRequest R (P.working (first R))),
        (∀ R, (base.plan R) = (P.cuts (first R)).plan (payment R)) ∧
        (∀ R, P.reserve (first R) = (S.scalar shape (X := V.carrier) rfl e).reserve (original R)) ∧
        (∀ R, (P.working (first R)).retainedJoins = R.retainedJoins) ∧
        (∀ R, (P.working (first R)).ordinary.larger ⊆ near) ∧
        (∀ R, 10 ≤ (P.working (first R)).taylorOrder) ∧
        (∀ a, service.Below (P.admission a)) ∧ ∀ a, [] ∈ (P.working a).derivatives := by
  obtain ⟨P, first, payment, _, selected⟩ :=
    S.exists_windowScalar_onFittedPlan_keepsAnswers shape e service base original paid small large planEq inside order ceiling phase
  exact ⟨P, first, payment, selected⟩

#print axioms PreparedListAnswers.exists_windowScalar_onFittedPlan_keepsAnswers
#print axioms PreparedListAnswers.exists_windowScalar_onFittedPlan

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
