import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.Separation.SuccessorFamilies
/-! # Successor families with numbers fixed by their requests

The rate of the deleted children before the last band reads, at every family of the chain of prefix families, a lower
bound of the angles, an upper bound of the side weights and lower bounds of the source and join precisions of the
bounds. The successor clause of a datum bounds the angles only from above and the side weights only from below (the
guards of a packet test) and lets the successor request refine the asked one further. `FamilyNumbers S θ W ρ` asks of
a selected family that its angles be at least `θ` times the ceilings of its request, its side weights at most the
larger of `W` and the minimum of its request, and its precisions at least `ρ`. `NumberedSuccessorFamilies D θ W ρ` is
the certified successor clause of the datum in which the successor request keeps the ceilings and the side minimum of
the asked request and the successor family has these numbers, and whose least shift is at most `shiftMax`.

It is a named premise. The payers are the successor constructions of the datums, which choose the angles and the side
weights of the successor families from the request and keep the precisions of their source.
Source: `03-separation.tex:91–147,1211–1287,1335–1392`; `02-flags.tex:581–727`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The angles of a selected family are at least `θ` times the ceilings of its request, its side weights at most the
larger of `W` and the side minimum of its request, and the source and join precisions of its bounds at least `ρ`. -/
def FamilyNumbers {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} {V : PacketAvailability C plan}
    {rateConstant : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R) (θ W ρ : ℝ) :
    Prop :=
  (∀ q j, θ * R.maximumJoinEpsilon j ≤ (S.family.test q).geometry.epsilon j) ∧
  (∀ q, (S.family.test q).geometry.sideWeight ≤ max W R.minimumSideWeight) ∧
  ρ ≤ S.bounds.sourcePrecision ∧ ρ ≤ S.bounds.joinPrecision

/-- Certified successor families whose requests keep the ceilings and the side minimum of the asked request, which
have the numbers `θ`, `W`, `ρ` and whose least shift is at most `shiftMax` (named premise). -/
def NumberedSuccessorFamilies (D : PacketData C) (θ W ρ shiftMax : ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R), D.uniform_forward_anchors.certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → R'.ordinary = R.ordinary →
    OrdinaryRoomFits C R R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧ OrdinaryRoomFits C R R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      R''.maximumJoinEpsilon = R'.maximumJoinEpsilon ∧ R''.minimumSideWeight = R'.minimumSideWeight ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ minShift ≤ shiftMax ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : ControlledHistoryFamily D R'',
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R'' S' ∧ FamilyNumbers S' θ W ρ

/-- Numbered successor families are successor families. -/
theorem NumberedSuccessorFamilies.successors {D : PacketData C} {θ W ρ shiftMax : ℝ}
    (h : NumberedSuccessorFamilies D θ W ρ shiftMax) : PacketSuccessorFamilies D := by
  intro R S hS R' hext _held hord hfit _background
  obtain ⟨R'', hrefines, hext', hfit', hjoins, hwindow, -, -, minShift, hmin, -, hback, next⟩ :=
    h R S hS R' hext hord hfit
  refine ⟨R'', hrefines, hext', hfit', hjoins, hwindow, minShift, hmin, hback, fun shift hshift => ?_⟩
  obtain ⟨S', hexact, hfloor, hsucc, hkept, hclock, hphase, hcert, -⟩ := next shift hshift
  exact ⟨S', hexact, hfloor, hsucc, hkept, hclock, hphase, hcert⟩

#print axioms FamilyNumbers
#print axioms NumberedSuccessorFamilies
#print axioms NumberedSuccessorFamilies.successors

end Hilbert16.CleanRoom
