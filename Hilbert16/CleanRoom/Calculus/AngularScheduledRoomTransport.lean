import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.CleanRoom.Calculus.AngularScheduledWindowFit
import Hilbert16.CleanRoom.Calculus.AngularCappedScalarLater
/-! # The finite schedule in its common ordinary window

A smaller ordinary room and a common cap restrict access to the
same selected phase replies. The selected transition data are unchanged.
Source: 03-separation.tex:91–112,142–147,1053–1115;
04-calculus.tex:34–77,223–241,505–534.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}
  {P P' : PreparedScalarAnswers carrier Out growth}

/-- Restrict the ordinary box and cap the admissible angles of a
working request. -/
def scheduledWindowRequest (O : OrdinaryRoom n b) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (R.lowerAngles cap positive).withRoom O

private theorem refines_scheduledWindowRequest {R Q : PacketRequest m n k b}
    (h : R.Refines Q) (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    (scheduledWindowRequest O cap positive R).Refines (scheduledWindowRequest O cap positive Q) := by
  obtain ⟨labels, joins, words, uses, side, angles, transitions, normalizations, jet, taylor, backstep,
    _, _, domains⟩ := h
  exact ⟨labels, joins, words, uses, side, fun j => min_le_min_right _ (angles j), transitions, normalizations,
    jet, taylor, backstep, subset_rfl, subset_rfl, domains⟩

private theorem later_scheduledWindowRequest {R Q : PacketRequest m n k b}
    (h : LaterRequestExtension R Q) (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    LaterRequestExtension (scheduledWindowRequest O cap positive R) (scheduledWindowRequest O cap positive Q) :=
  ⟨refines_scheduledWindowRequest h.1 O cap positive, fun j inJoins => min_le_min_right _ (h.2.1 j inJoins), h.2.2⟩

private theorem firstLeafRootRequest_scheduledWindowRequest (O : OrdinaryRoom n b) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) (R : PacketRequest m n k b) (ell : Space m) :
    firstLeafRootRequest F (scheduledWindowRequest O cap positive R) ell =
      scheduledWindowRequest O cap positive (firstLeafRootRequest F R ell) := rfl

private theorem childRequestAt_scheduledWindowRequest (O : OrdinaryRoom n b) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) (R : PacketRequest m n k b) (p : Fin m) (ell : Space m)
    (a ε : ℝ) (ε0 : 0 < ε) :
    childRequestAt Out (scheduledWindowRequest O cap positive R) p ell a ε ε0 =
      scheduledWindowRequest O cap positive (childRequestAt Out R p ell a ε ε0) := by
  have angles : (childRequestAt Out (scheduledWindowRequest O cap positive R) p ell a ε ε0).maximumJoinEpsilon =
      (scheduledWindowRequest O cap positive (childRequestAt Out R p ell a ε ε0)).maximumJoinEpsilon := by
    funext j
    by_cases same : j = p
    · subst j
      simp only [childRequestAt, scheduledWindowRequest, PacketRequest.lowerAngles, PacketRequest.withRoom, if_true]
      exact min_right_comm _ _ _
    · simp [childRequestAt, scheduledWindowRequest, PacketRequest.lowerAngles, PacketRequest.withRoom, same]
  unfold childRequestAt scheduledWindowRequest PacketRequest.lowerAngles PacketRequest.withRoom at angles ⊢
  congr 1

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
