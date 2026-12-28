import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ReservedWindowPhaseWords
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledParentEntries
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
/-! # Scheduled continuations of a scalar phase

The child request acts strictly after all held joins. Its new labels
lie in the child's own nonterminal band and the phase uses the
empty word already present at the previous level.
Source: `03-separation.tex:115–147,191–205,1053–1115,1211–1255`;
`04-calculus.tex:34–77,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ} {V : ServedChart C}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

/-- The continuation service at a selected scalar, restricted to
requests that preserve the items and words on the held domains. -/
def ScheduledScalarData.GuardedLater (P : ScheduledScalarData carrier Out growth) : Prop :=
  ∀ a R, LaterRequestExtension (P.working a) R → HeldDemandsKept (P.working a) R →
    ∃ a', PaysFiniteRequest R (P.working a') ∧
      LaterRequestExtension (P.working a) (P.working a') ∧ (P.working a').retainedJoins = R.retainedJoins ∧
      (OrdinaryRoomFits Out ((P.working a).withRoom R.ordinary) R →
        BackgroundRoomFits Out ((P.working a).withRoom R.ordinary) R →
        R.ordinary.larger ⊆ (P.working a').ordinary.larger ∧
        OrdinaryRoomFits Out ((P.working a).withRoom R.ordinary) (P.working a'))

theorem ScheduledPreparedListAnswers.scalarLater (S : ScheduledPreparedListAnswers V L G)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (e : Fin v) :
    (S.toPreparedListAnswerData.scheduledScalar shape e).GuardedLater := by
  rintro ⟨⟨a, O⟩, on, small, large⟩ R later kept
  have original : LaterRequestExtension ((S.working a).member e) R := laterRequest_of_smallerRoom small large later
  have asked (e' : Fin v) (here : e' ∈ ({e} : Set (Fin v))) :
      (ListRequest.common v R).member e' = R ∧ e' = e := ⟨rfl, here⟩
  have hold : HeldDemandsKept ((S.working a).member e) R :=
    ⟨kept.words, ⟨kept.items.labels, kept.items.uses, kept.items.normalizations, kept.items.transitions, kept.items.earlierTransitions⟩,
      fun j hj => kept.entries j hj⟩
  obtain ⟨a', on', each, joins, fits⟩ := S.later a {e} (ListRequest.common v R) ⟨e, rfl⟩ on
    (fun e' here => by obtain ⟨_, rfl⟩ := asked e' here; exact original)
    (fun e' here => by obtain ⟨_, rfl⟩ := asked e' here; exact hold)
  obtain ⟨paid, extension⟩ := each e rfl
  have before := later.1
  have after := paid.refines
  refine ⟨⟨⟨a', (S.working a').controls.ordinary⟩, on', Subset.rfl, Subset.rfl⟩, paid,
    laterRequest_to_smallerRoom extension (after.2.2.2.2.2.2.2.2.2.2.2.1.trans before.2.2.2.2.2.2.2.2.2.2.2.1)
      (after.2.2.2.2.2.2.2.2.2.2.2.2.1.trans before.2.2.2.2.2.2.2.2.2.2.2.2.1), joins, fun fit background => ?_⟩
  obtain ⟨room, member⟩ := fits
    (fun e' here => by obtain ⟨_, rfl⟩ := asked e' here; exact fit)
    (fun e' here => by obtain ⟨_, rfl⟩ := asked e' here; exact background)
  exact ⟨room, member e rfl⟩

theorem ScheduledScalarData.GuardedLater.withCarrier {P : ScheduledScalarData carrier Out growth} (later : P.GuardedLater)
    (Y : FamilyCarrier Out) (room : Y.room = carrier.room) (background : Y.background = carrier.background)
    (power : Y.sidePower = carrier.sidePower) : (P.withCarrier Y room background power).GuardedLater :=
  later

/-- Use the original upper angle on held joins when the selected answer
has subsequently been restricted to a common ceiling. -/
def restoreHeldAngles (R Q : PacketRequest m n k b) : PacketRequest m n k b :=
  { Q with
    maximumJoinEpsilon := fun j => if j ∈ R.retainedJoins then R.maximumJoinEpsilon j else Q.maximumJoinEpsilon j
    maximumJoinEpsilon_positive := fun j => by
      split_ifs
      · exact R.maximumJoinEpsilon_positive j
      · exact Q.maximumJoinEpsilon_positive j }

theorem laterAtRestrictedAngles {R Q : PacketRequest m n k b} {cap : Fin m → ℝ} {positive : ∀ j, 0 < cap j}
    (later : LaterRequestExtension (R.lowerAngles cap positive) Q) :
    LaterRequestExtension R (restoreHeldAngles R Q) ∧
      ∀ W, PaysFiniteRequest (restoreHeldAngles R Q) W → LaterRequestExtension R W →
        PaysFiniteRequest Q (W.lowerAngles cap positive) ∧
        LaterRequestExtension (R.lowerAngles cap positive) (W.lowerAngles cap positive) := by
  classical
  let lower (W : PacketRequest m n k b) := W.lowerAngles cap positive
  let native := restoreHeldAngles R Q
  have nativeLater : LaterRequestExtension R native := by
    obtain ⟨⟨labels, joins, words, uses, side, angles, transitions, normalizations, jet, taylor, backstep,
      smaller, larger, domains⟩, _, buffers, safe, collar, norms, kept⟩ := later
    refine ⟨⟨labels, joins, words, uses, side, ?_, transitions, normalizations, jet, taylor, backstep,
      smaller, larger, domains⟩, ?_, buffers, safe, collar, norms, kept⟩
    · intro j
      by_cases held : j ∈ R.retainedJoins
      · simp [native, restoreHeldAngles, held]
      · simpa only [native, restoreHeldAngles, ite_eq_right held] using (angles j).trans (min_le_left _ _)
    · intro j held
      simp [native, restoreHeldAngles, held]
  refine ⟨nativeLater, fun W paid laterNative => ?_⟩
  have keeps (j : Fin m) (held : j ∈ R.retainedJoins) : (lower R).maximumJoinEpsilon j = Q.maximumJoinEpsilon j :=
    le_antisymm (later.2.1 j held) (later.1.2.2.2.2.2.1 j)
  have payAngles (j : Fin m) : (lower W).maximumJoinEpsilon j ≤ Q.maximumJoinEpsilon j := by
    have angles := paid.refines.2.2.2.2.2.1 j
    by_cases held : j ∈ R.retainedJoins
    · rw [← keeps j held]
      change min (W.maximumJoinEpsilon j) (cap j) ≤ min (R.maximumJoinEpsilon j) (cap j)
      exact min_le_min_right _ (by simpa only [restoreHeldAngles, ite_eq_left held] using angles)
    · exact (min_le_left _ _).trans (by simpa only [restoreHeldAngles, ite_eq_right held] using angles)
  have payment : PaysFiniteRequest Q (lower W) := by
    obtain ⟨labels, joins, words, uses, side, _, transitions, normalizations, jet, taylor, backstep,
      smaller, larger, domains⟩ := paid.refines
    exact ⟨⟨labels, joins, words, uses, side, payAngles, transitions, normalizations, jet, taylor, backstep,
      smaller, larger, domains⟩, paid.buffers, paid.safe, paid.collar⟩
  have extension : LaterRequestExtension (lower R) (lower W) := by
    obtain ⟨⟨labels, joins, words, uses, side, angles, transitions, normalizations, jet, taylor, backstep,
      smaller, larger, domains⟩, keep, buffers, safe, collar, norms, kept⟩ := laterNative
    exact ⟨⟨labels, joins, words, uses, side, fun j => min_le_min_right _ (angles j), transitions, normalizations,
      jet, taylor, backstep, smaller, larger, domains⟩, fun j held => min_le_min_right _ (keep j held),
      buffers, safe, collar, norms, kept⟩
  exact ⟨payment, extension⟩

#print axioms laterAtRestrictedAngles

/-- Only the new join angles may be narrowed by a common cap. -/
theorem ScheduledScalarData.GuardedLater.withAngularCap {P : ScheduledScalarData carrier Out growth} (serve : P.GuardedLater)
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    (P.withAngularCap shape cap positive).GuardedLater := by
  intro a Q later heldItems
  change LaterRequestExtension ((P.working a).lowerAngles cap positive) Q at later
  let R := P.working a
  let native := restoreHeldAngles R Q
  obtain ⟨nativeLater, transfer⟩ := laterAtRestrictedAngles later
  have kept : HeldDemandsKept R native :=
    ⟨heldItems.words, ⟨heldItems.items.labels, heldItems.items.uses, heldItems.items.normalizations, heldItems.items.transitions, heldItems.items.earlierTransitions⟩,
      fun j hj => heldItems.entries j hj⟩
  obtain ⟨a', paid, laterNative, joins, fit⟩ := serve a native nativeLater kept
  obtain ⟨payment, extension⟩ := transfer _ paid laterNative
  refine ⟨a', payment, extension, joins, fun compatible => ?_⟩
  exact fit compatible

/-- The extra labels of the child request have band `p + 1`.
They are beyond the entering band of each held join. -/
theorem heldDemandsKept_childPhase (R : PacketRequest m n k b)
    (p : Fin m) (hp : p.val + 1 < m) (ell : Space m) (a step : ℝ)
    (held : ∀ j ∈ R.retainedJoins, j < p) (phase : [] ∈ R.derivatives)
    (parents : PhaseParents R p ell) :
    HeldDemandsKept R (withPhase (childRequestAt C R p ell a 1 one_pos) step) := by
  classical
  have later := childRequestAt_extension (C := C) R p ell held a 1 one_pos
  refine ⟨fun _ => ?_, ⟨?_, fun _ _ _ used _ => used, ?_, ?_, ?_⟩, ?_⟩
  · rw [withPhase_childRequestAt_derivatives R p ell a 1 one_pos step phase]
  · intro j hj l label position
    have earlier := held j hj
    have exclude (s : Bool) (x : ℝ)
        (eq : l = (s, PacketLabel.child p (prefixCoefficients ell p) x)) : False := by
      subst l
      change p.val + 1 ≤ j.val + 1 ∨ p.val + 1 = m at position
      omega
    change l ∈ (childRequestAt C R p ell a 1 one_pos).labels at label
    simp only [childRequestAt, laterChildLabels, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image] at label
    rcases label with old | ((yes | no) | (⟨x, _, yes⟩ | ⟨x, _, no⟩))
    · exact old
    · exact (exclude true a yes).elim
    · exact (exclude false a no).elim
    · exact (exclude true x yes.symm).elim
    · exact (exclude false x no.symm).elim
  · intro j hj r hr
    exact or_iff_not_imp_left.mpr fun fresh => later.2.2.2.2.2.1 r hr fresh j hj
  · intro j _ t chosen _ fresh
    change t ∈ R.transitions ++ [⟨true, p, prefixCoefficients ell p, childBudget a⟩,
      ⟨false, p, prefixCoefficients ell p, childBudget a⟩] at chosen
    rcases List.mem_append.mp chosen with old | child
    · exact (fresh old).elim
    simp only [List.mem_cons, List.not_mem_nil, or_false] at child
    rcases child with rfl | rfl
    · exact parents p le_rfl true
    · exact parents p le_rfl false
  · intro j hj t chosen before
    change t ∈ R.transitions ++ [⟨true, p, prefixCoefficients ell p, childBudget a⟩,
      ⟨false, p, prefixCoefficients ell p, childBudget a⟩] at chosen
    rcases List.mem_append.mp chosen with old | child
    · exact old
    simp only [List.mem_cons, List.not_mem_nil, or_false] at child
    rcases child with rfl | rfl <;> exact (not_le_of_gt (held j hj) before).elim
  · intro j hj
    refine ⟨?_, fun _ used fresh => (fresh used).elim,
      fun t mem fresh deep => parents.steps (a := childBudget a) mem fresh deep⟩
    intro l mem fresh deep
    change l ∈ (childRequestAt C R p ell a 1 one_pos).labels at mem
    simp only [childRequestAt, laterChildLabels, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image] at mem
    rcases mem with old | ((yes | no) | (⟨x, _, yes⟩ | ⟨x, _, no⟩))
    · exact (fresh old).elim
    · subst l
      exact parents.child true a deep
    · subst l
      exact parents.child false a deep
    · subst l
      exact parents.child true x deep
    · subst l
      exact parents.child false x deep

#print axioms ScheduledPreparedListAnswers.scalarLater
#print axioms ScheduledScalarData.GuardedLater.withAngularCap
#print axioms heldDemandsKept_childPhase

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
