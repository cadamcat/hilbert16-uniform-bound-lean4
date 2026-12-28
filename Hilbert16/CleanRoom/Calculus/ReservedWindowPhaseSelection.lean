import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedWindowListScalar
import Hilbert16.CleanRoom.Calculus.ReservedWindowPhaseWords
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.RequestRooms.AngularRooms
/-! # Reserve the phase word in the chosen scalar answers -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

/-- Select only answers which already carry the empty word used by the
phase comparison. Its request and cut data are the original ones, and
later extensions retain this word.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77`. -/
def PreparedScalarAnswers.withReservedPhaseWord (P : PreparedScalarAnswers carrier Out growth) :
    PreparedScalarAnswers carrier Out growth where
  Answer := {a : P.Answer // [] ∈ (P.working a).derivatives}
  working a := P.working a.val
  cuts a := P.cuts a.val
  ordinary a := P.ordinary a.val
  background a := P.background a.val
  later a R extending := by
    obtain ⟨a', payment, later, joins, fits⟩ := P.later a.val R extending
    refine ⟨⟨a', later.1.2.2.1 a.property⟩, payment, later, joins, fits⟩
  reserve a := P.reserve a.val
  reserve_nonnegative a := P.reserve_nonnegative a.val
  reply a := P.reply a.val

/-- Adding the phase request preserves the paid word set whenever the
earlier answer already carries it and the new request keeps that word.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`. -/
theorem withPhase_preserves_reservedWords {R W : PacketRequest m n k b}
    (later : LaterRequestExtension R W) (phase : [] ∈ R.derivatives) (step : ℝ) :
    (withPhase W step).derivatives = W.derivatives := by
  change insert [] W.derivatives = _
  exact Finset.insert_eq_of_mem (later.1.2.2.1 phase)

/-- The selected list occurrence reserves the phase word at its first
answer, so that later chart comparisons read that same word.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,223–241`. -/
theorem PreparedListAnswers.exists_windowScalar_with_reservedPhase
    (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v) (core : (L e).core = C)
    (service : RoomService V near) :
    ∃ (P : PreparedScalarAnswers V.carrier C (G e)) (first : PacketRequest m n k b → P.Answer),
      (∀ R, PaysFiniteRequest R (P.working (first R))) ∧
      (∀ R, (P.working (first R)).retainedJoins = R.retainedJoins) ∧
      (∀ R, (P.working (first R)).ordinary.larger ⊆ near) ∧
      (∀ R, 10 ≤ (P.working (first R)).taylorOrder) ∧
      (∀ a, service.Below (P.admission a)) ∧ ∀ a, [] ∈ (P.working a).derivatives := by
  obtain ⟨P, first, paid, joins, within, order, below⟩ := S.exists_windowScalar shape e core service
  let Q := P.withReservedPhaseWord
  let select (R : PacketRequest m n k b) : Q.Answer :=
    ⟨first (withPhase R 0), (paid (withPhase R 0)).refines.2.2.1 (Finset.mem_insert_self _ _)⟩
  refine ⟨Q, select, ?_, fun R => joins (withPhase R 0), fun R => within (withPhase R 0),
    fun R => order (withPhase R 0), fun a => below a.val, fun a => a.property⟩
  intro R
  have preparatory : PaysFiniteRequest R (withPhase R 0) :=
    ⟨withPhase_refines R 0, fun _ h => h, le_rfl, le_rfl⟩
  exact preparatory.trans (paid (withPhase R 0))

#print axioms PreparedScalarAnswers.withReservedPhaseWord
#print axioms withPhase_preserves_reservedWords
#print axioms PreparedListAnswers.exists_windowScalar_with_reservedPhase

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
