import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowPhaseSelection
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # The common initial answer with the planned controls and phase word -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C}
  {L : Fin v → FrameAtom C} {growth : Fin v → PacketRequest m n k b → ℝ}

private theorem PreparedListAnswers.exists_commonAnswer_overPreparedPlan
    (S : PreparedListAnswers V L growth) (context : PacketData C) (R ask : PacketRequest m n k b)
    (preparation : PaysFiniteRequest ((context.plan R).working.withItems R) ask)
    (kept : ask.retainedJoins = (context.plan R).working.retainedJoins) :
    ∃ (a : S.Answer) (W : PacketRequest m n k b),
      S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧ PaysFiniteRequest R W ∧ PaysFiniteRequest ask W ∧
      W.retainedJoins = R.retainedJoins ∧ [] ∈ W.derivatives ∧
      (context.plan R).working.Refines (W.withItems (context.plan R).working) := by
  let contextRequest := (context.plan R).working
  let phased := withPhase ask 0
  obtain ⟨ceiling, positive, all⟩ := S.initial phased
  obtain ⟨_, _, _, _, _, serve⟩ := all phased (PacketRequest.SameItems.refl phased)
  obtain ⟨a, W, on, same, later, joins, _⟩ := serve (phased.lowerAngles ceiling positive)
    (phased.sameBeforeCeiling_lowerAngles ceiling positive) fun j _ => phased.lowerAngles_below ceiling positive j
  have atPhase : PaysFiniteRequest phased W :=
    (phased.pays_lowerAngles ceiling positive).trans (pays_of_later later)
  have prep : PaysFiniteRequest ask phased :=
    ⟨withPhase_refines ask 0, fun _ h => h, le_rfl, le_rfl⟩
  have contextFit : R.Refines (contextRequest.withItems R) := by
    obtain ⟨_, joins, _, _, side, angle, _, _, jet, taylor, backstep, small, large, _⟩ :=
      (context.plan R).refines
    exact ⟨Subset.rfl, joins, Subset.rfl, fun _ h => h, side, angle, fun _ h => h, Subset.rfl,
      jet, taylor, backstep, small, large, fun _ h => h⟩
  have contextPays : PaysFiniteRequest R (contextRequest.withItems R) :=
    ⟨contextFit, (context.plan R).buffer_requests, (context.plan R).safe_interval, (context.plan R).collar_window⟩
  have joined : W.retainedJoins = R.retainedJoins := joins.trans (kept.trans (context.availability.initial_joins R))
  have phase : [] ∈ W.derivatives := atPhase.refines.2.2.1 (Finset.mem_insert_self _ _)
  have payment := prep.trans atPhase
  refine ⟨a, W, on, same, contextPays.trans (preparation.trans payment), payment, joined, phase, ?_⟩
  obtain ⟨_, joins, _, _, side, angle, _, _, jet, taylor, backstep, small, large, _⟩ :=
    (preparation.trans payment).refines
  exact ⟨Subset.rfl, joins, Subset.rfl, fun _ h => h, side, angle, fun _ h => h, Subset.rfl,
    jet, taylor, backstep, small, large, fun _ h => h⟩

/-- The selected common initial answer pays the planned controls of the
context at the original request and the empty word for phase estimates.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,223–241`. -/
theorem PreparedListAnswers.exists_commonAnswer_overPlan_with_phase
    (S : PreparedListAnswers V L growth) (context : PacketData C) (R : PacketRequest m n k b) :
    ∃ (a : S.Answer) (W : PacketRequest m n k b),
      S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧ PaysFiniteRequest R W ∧
      W.retainedJoins = R.retainedJoins ∧ [] ∈ W.derivatives ∧
      (context.plan R).working.Refines (W.withItems (context.plan R).working) := by
  let ask := (context.plan R).working.withItems R
  have payment : PaysFiniteRequest ask ask := ⟨ask.refines_refl, fun _ h => h, le_rfl, le_rfl⟩
  obtain ⟨a, W, on, same, paid, _, joins, phase, fit⟩ :=
    S.exists_commonAnswer_overPreparedPlan context R ask payment rfl
  exact ⟨a, W, on, same, paid, joins, phase, fit⟩

/-- Choose the common initial answer in the service room, at its angle
ceiling and with sufficient Taylor order for the later phase comparison.
The answer keeps the numerical controls of the original context plan.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,223–241`. -/
theorem PreparedListAnswers.exists_commonAnswer_overPlan_inPhaseRoom
    (S : PreparedListAnswers V L growth) (context : PacketData C) (R : PacketRequest m n k b)
    {near : Set (ComplexSpace n)} (service : RoomService V near) :
    ∃ (a : S.Answer) (W : PacketRequest m n k b),
      S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧ PaysFiniteRequest R W ∧
      W.retainedJoins = R.retainedJoins ∧ [] ∈ W.derivatives ∧
      (context.plan R).working.Refines (W.withItems (context.plan R).working) ∧
      W.ordinary.larger ⊆ near ∧ 10 ≤ W.taylorOrder ∧ ∀ j, W.maximumJoinEpsilon j ≤ service.ceiling 0 j := by
  let contextAsk := (context.plan R).working.withItems R
  obtain ⟨ask, preparation, kept, inside, order, cap⟩ := exists_paidRequestIn contextAsk
    service.neighbourhood.opened service.neighbourhood.contains (service.ceiling 0) (service.ceiling_positive 0)
  obtain ⟨a, W, on, same, paid, atAsk, joins, phase, fit⟩ :=
    S.exists_commonAnswer_overPreparedPlan context R ask preparation kept
  exact ⟨a, W, on, same, paid, joins, phase, fit,
    atAsk.refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans inside,
    order.trans atAsk.refines.2.2.2.2.2.2.2.2.2.1, fun j => (atAsk.refines.2.2.2.2.2.1 j).trans (cap j)⟩

#print axioms PreparedListAnswers.exists_commonAnswer_overPlan_with_phase
#print axioms PreparedListAnswers.exists_commonAnswer_overPlan_inPhaseRoom

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
