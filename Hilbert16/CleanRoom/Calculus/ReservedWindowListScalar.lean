import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
/-! # The initial prepared scalar selected from an answered list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

/-- Select the first working requests of the literal scalar projection.
Its ordinary room and admission are those of the selected list answer.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,223–241`. -/
theorem PreparedListAnswers.exists_windowScalar_onAnswer (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (service : RoomService V near) :
    let P := (S.scalar (X := V.carrier) shape rfl e).below (service.ceiling 0)
    ∃ (first : PacketRequest m n k b → P.Answer),
      (∀ R, PaysFiniteRequest R (P.working (first R))) ∧
      (∀ R, (P.working (first R)).retainedJoins = R.retainedJoins) ∧
      (∀ R, (P.working (first R)).ordinary.larger ⊆ near) ∧
      (∀ R, 10 ≤ (P.working (first R)).taylorOrder) ∧
      ∀ a, service.Below (P.admission a) := by
  classical
  dsimp only
  let scalar := S.scalar (X := V.carrier) shape rfl e
  let P := scalar.below (service.ceiling 0)
  have pick (R : PacketRequest m n k b) : ∃ a : P.Answer,
      PaysFiniteRequest R (P.working a) ∧ (P.working a).retainedJoins = R.retainedJoins ∧
        (P.working a).ordinary.larger ⊆ near ∧ 10 ≤ (P.working a).taylorOrder := by
    obtain ⟨U, paidU, joinsU, insideU, orderU, boundedU⟩ :=
      exists_paidRequestIn R service.neighbourhood.opened service.neighbourhood.contains
        (service.ceiling 0) (service.ceiling_positive 0)
    obtain ⟨ceiling, positive, initial⟩ := S.initial U
    obtain ⟨_, _, _, _, _, serve⟩ := initial U (PacketRequest.SameItems.refl U)
    obtain ⟨a, W, on, equal, later, joins, _, _, _, _⟩ :=
      serve (U.lowerAngles ceiling positive) (U.sameBeforeCeiling_lowerAngles ceiling positive)
        (fun j _ => U.lowerAngles_below ceiling positive j)
    let selected : scalar.Answer :=
      ⟨(a, (S.working a).controls.ordinary), S.on_subset a _ _ (subset_univ _) on, Subset.rfl, Subset.rfl⟩
    have read : scalar.working selected = W := equal e
    have low (j : Fin m) : (scalar.working selected).maximumJoinEpsilon j ≤ service.ceiling 0 j := by
      rw [read]
      exact (later.1.2.2.2.2.2.1 j).trans ((min_le_left _ _).trans (boundedU j))
    have payment : PaysFiniteRequest U W := (U.pays_lowerAngles ceiling positive).trans (pays_of_later later)
    let answer : P.Answer := ⟨selected, low⟩
    refine ⟨answer, ?_⟩
    change PaysFiniteRequest R (scalar.working selected) ∧
      (scalar.working selected).retainedJoins = R.retainedJoins ∧
      (scalar.working selected).ordinary.larger ⊆ near ∧ 10 ≤ (scalar.working selected).taylorOrder
    rw [read]
    exact ⟨paidU.trans payment, joins.trans joinsU,
      payment.refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans insideU,
      orderU.trans payment.refines.2.2.2.2.2.2.2.2.2.1⟩
  choose first paid joins inside orders using pick
  have below (a : P.Answer) : service.Below (P.admission a) :=
    ⟨max (P.working a).jetOrder (P.working a).taylorOrder, le_max_left _ _, le_max_right _ _, a.2⟩
  exact ⟨first, paid, joins, inside, orders, below⟩

/-- Select the scalar of the actual list occurrence, with its own cuts
and reserve. The first request fits the germ room, and every selected
admission is below the ceiling of the service for its orders.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,223–241,494–537`. -/
theorem PreparedListAnswers.exists_windowScalar (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v) (core : (L e).core = C)
    (service : RoomService V near) :
    ∃ (P : PreparedScalarAnswers V.carrier C (G e)) (first : PacketRequest m n k b → P.Answer),
      (∀ R, PaysFiniteRequest R (P.working (first R))) ∧
      (∀ R, (P.working (first R)).retainedJoins = R.retainedJoins) ∧
      (∀ R, (P.working (first R)).ordinary.larger ⊆ near) ∧
      (∀ R, 10 ≤ (P.working (first R)).taylorOrder) ∧
      ∀ a, service.Below (P.admission a) := by
  let P := (S.scalar (X := V.carrier) shape rfl e).below (service.ceiling 0)
  obtain ⟨first, paid, joins, inside, orders, below⟩ := S.exists_windowScalar_onAnswer shape e service
  have finish (Out : PacketCore Tag F n b) (same : (L e).core = Out) :
      ∃ (K : PreparedScalarAnswers V.carrier Out (G e)) (f : PacketRequest m n k b → K.Answer),
        (∀ R, PaysFiniteRequest R (K.working (f R))) ∧
        (∀ R, (K.working (f R)).retainedJoins = R.retainedJoins) ∧
        (∀ R, (K.working (f R)).ordinary.larger ⊆ near) ∧
        (∀ R, 10 ≤ (K.working (f R)).taylorOrder) ∧
        ∀ a, service.Below (K.admission a) := by
    subst Out
    exact ⟨P, first, paid, joins, inside, orders, below⟩
  exact finish C core

#print axioms PreparedListAnswers.exists_windowScalar_onAnswer
#print axioms PreparedListAnswers.exists_windowScalar

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
