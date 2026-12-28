import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedFullSeam
import Hilbert16.CleanRoom.Calculus.AngularPreparedSelectedSeam
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.NumberChainRates
import Hilbert16.CleanRoom.Calculus.NumberEarlierUpgrades
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffAdvance
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffSuccessors
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.ZeroLeafChildNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CutoffEnvelope
/-! # The selected phase and its child contour

The finite choices precede the numerical contours. Each estimate
uses the recorded scalar answer at the chosen occurrence and the
certified histories of the same calculation.
Source: `03-separation.tex:1053–1115,1211–1255,1335–1354`;
`04-calculus.tex:34–77,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}

/-- The selected child uses the exact later cutoff reply. The fresh seam
is controlled by the prescribed earlier siblings of this prefix. -/
structure ScheduledChildContour (V : ServedChart C) (near : Set (ComplexSpace n))
    (D : PacketData C) (P : ScheduledScalarData V.carrier C growth)
    (R : PacketRequest m n k b) (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (oldAngles : Fin m → ℝ) (numbers : ℝ → EarlierUpgradeNumbers) where
  answer : P.Answer
  angle : Fin m → ℝ
  epsilon : ℝ
  gap : ℝ
  precision : ℝ
  lead : ℝ
  phase : [] ∈ (P.working answer).derivatives
  backstep : R.backstep < (P.admission answer).backstep
  positive : ∀ j, 0 < angle j
  cap : ∀ j, angle j ≤ (P.admission answer).maximumJoinEpsilon j
  small : angle p ≤ epsilon
  gap_positive : 0 < gap
  precision_positive : 0 < precision
  lead_nonnegative : 0 ≤ lead
  retained : ∀ j ∈ R.retainedJoins, angle j = oldAngles j
  narrowed : ∀ j ∉ R.retainedJoins, 2 * angle j ≤ oldAngles j
  demands : (childRequestAt C R p ell a 1 one_pos).Refines (P.working answer)
  room : R.ordinary.larger ⊆ (P.working answer).ordinary.larger
  window : R.collarWindowConstant ≤ (P.working answer).collarWindowConstant
  joins : (P.working answer).retainedJoins = insert p R.retainedJoins
  cutoff : P.PreciseAtWithCutoffs answer angle 0 0
  seam : PreparedSuccessorCollarControlAtContours (V := V) (near := near) (growth := growth)
    R (childRequestAt C R p ell a 1 one_pos) p ell a hp epsilon gap precision lead lead
    (SelectedEarlierReady (earlierChildSet_finite C p ell a).toFinset numbers : TerminalWorkingPrefix D p ell → Prop)

/-- The selected answer fixes the finite phase request. The earlier
sibling estimates then choose angles within its numeric window. -/
theorem ScheduledPhaseSelection.exists_childContourOn
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth) (parent : P.Answer)
    (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (chosen : ScheduledPhaseSelection P parent (childRequestAt C (P.working parent) p ell a 1 one_pos))
    (cutoffs : ∀ angles, P.PreciseAtWithCutoffs chosen.answer angles 0 0)
    (oldAngles extra : Fin m → ℝ) (old0 : ∀ j, 0 < oldAngles j) (extra0 : ∀ j, 0 < extra j)
    (oldCap : ∀ j ∈ (P.working parent).retainedJoins, oldAngles j ≤ (P.working parent).maximumJoinEpsilon j)
    (freshBand : p ∉ (P.working parent).retainedJoins)
    (numbers : ℝ → EarlierUpgradeNumbers) :
    ∃ B : ScheduledChildContour V near D P (P.working parent) p ell a hp oldAngles numbers,
      B.answer = chosen.answer ∧ ∀ j ∉ (P.working parent).retainedJoins, B.angle j ≤ extra j := by
  let R := P.working parent
  obtain ⟨ε, κ, clock, ε0, κ0, clock0, schedule⟩ :=
    exists_child_preparation_of_earlier_numbers (C := C) (p := p) (ell := ell) a (fun c _ => numbers c)
  obtain ⟨δ, δ0, gap⟩ := childGapAt (C := C) p ell a
  obtain ⟨angle, bounds, retained, narrowed⟩ := chosen.exists_angles oldAngles (fun j => min (extra j) ε)
    old0 (fun j => lt_min (extra0 j) ε0) oldCap
  have fresh := preparedSuccessorCollarControl_fullEarlier (V := V) (near := near)
    (growth := growth) (D := D) R a hp ε δ κ clock δ0 κ0 gap numbers (fun c hc => schedule c hc)
  let B : ScheduledChildContour V near D P R p ell a hp oldAngles numbers :=
    ⟨chosen.answer, angle, ε, δ, κ, clock, chosen.phase, chosen.earlier_admission,
      fun j => (bounds j).1, fun j => (bounds j).2,
      ((narrowed p freshBand).2).trans (min_le_right _ _), δ0, κ0, clock0, retained,
      fun j hj => (narrowed j hj).1, chosen.refines, chosen.fit,
      (le_max_left R.collarWindowConstant (2 : ℝ)).trans chosen.paid.collar,
      chosen.joins, cutoffs angle, fresh⟩
  exact ⟨B, rfl, fun j hj => ((narrowed j hj).2).trans (min_le_left _ _)⟩

section

variable {G : PacketRequest m n k b → ℝ}
  {R : PacketRequest m n k b} {p : Fin m} {ell : Space m} {a : ℝ} {hp : p.val + 1 < m}
  {eps : Fin m → ℝ} {numbers : ℝ → EarlierUpgradeNumbers}

set_option maxHeartbeats 6000000 in
/-- Read the donor at the chosen contour, using only the numerical
precision of its fresh seam. Neither the old family nor the old
sources are required to have a common positive lower bound. -/
theorem ScheduledChildContour.exists_workingDonor
    {V : ServedChart C} {near : Set (ComplexSpace n)} {D : PacketData C}
    {answers : ScheduledScalarData V.carrier C G}
    (B : ScheduledChildContour V near D answers R p ell a hp eps numbers)
    (recorded : ScheduledCutoffContinuation V near D answers B.answer)
    (tails : TrackedCertificatesOnTails V near D G) (regime : PacketRegimeWitness C)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a))
    (O : OrdinaryRoom n b) (room : O.larger ⊆ R.ordinary.larger)
    (closed : ∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins)
    (old side power : ℝ) (old0 : 0 ≤ old) (powerLow : 2 < power) (powerHigh : power ≤ V.power) :
    ∃ (next : EarlierUpgradeNumbers) (shift weight : ℝ), 0 ≤ shift ∧ 0 ≤ next.clock ∧
      ∀ Q : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithCharges V near G O R old side power 0 eps Q →
        ∀ U : WorkingEarlierUpgrades Q a,
          (∀ c (hc : c ∈ earlierChildSet C p ell a), (numbers c).PaysWorking (U c hc)) →
          ∃ (N M : ℕ) (Q' : TerminalWorkingPrefix D p ell)
            (donor T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p a))
            (upgrade : WorkingChildUpgrade Q' a),
            WorkingPrefixTail Q Q' (M + N) ∧ WorkingPrefixTail donor T M ∧
            WindowWorkingPrefixWithCharges V near G O R old side power 0 eps Q' ∧
            next.PaysWorking upgrade ∧ CofinalRoomAdvance Q.source donor.source N shift ∧
            ∀ i, (upgrade.upgrade i).contourHistory = T.source.history i ∧ p < (upgrade.upgrade i).contourLevel ∧
              (upgrade.upgrade i).selected.geometry.sideWeight = weight ∧ power ≤ (upgrade.upgrade i).selected.geometry.sidePower := by
  obtain ⟨e, e0, minimum⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) B.angle (fun j _ => B.positive j)
  obtain ⟨acoef, acoef0, coefficient⟩ := exists_positive_coefficient_lower F.coefficient
  let σ := (min (isolationRate a (B.angle p) B.gap B.precision / 2) 1) ^ 2
  have σ0 : 0 < σ := pow_pos (lt_min (half_pos (isolationRate_pos (B.positive p) B.gap_positive B.precision_positive)) one_pos) _
  have σ1 : σ ≤ 1 := pow_le_one₀ (lt_min (half_pos (isolationRate_pos (B.positive p) B.gap_positive B.precision_positive))
    one_pos).le (min_le_right _ _)
  let sumAngles := ∑ j, B.angle j
  let sumCoefficients := ∑ r, ∑ l, |F.coefficient r l|
  let rate := weightedUpgradeRate m σ e (3 * (Real.exp 1 + 1)) 6 acoef sumCoefficients sumAngles
  have rate0 : 0 < rate := weightedUpgradeRate_pos m σ0 e0 (by positivity) acoef0
    (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.sum_nonneg fun j _ => (B.positive j).le)
  obtain ⟨shift, clock, weight, shift0, _, step⟩ := exists_nestedCutoffDonor_of_scheduledContinuation V near D answers
    B.answer recorded tails regime B.backstep p ell a hp zero B.angle B.positive B.cap power (side + 1)
    powerLow powerHigh B.small B.lead_nonnegative old0 one_pos B.seam
    (childRequestAtNamed_refinesExceptAngles B.demands.exceptAngles) B.demands.exceptAngles B.window B.joins B.cutoff
    e σ sumAngles acoef e0 σ0 σ1 acoef0 coefficient (fun j _ => minimum j (Set.mem_univ _)) le_rfl le_rfl
  refine ⟨⟨rate, e, max 0 clock, rate0, e0⟩, shift, weight, shift0, le_max_left _ _, ?_⟩
  intro Q state U paid
  have siblings : SelectedEarlierReady (earlierChildSet_finite C p ell a).toFinset numbers Q := by
    classical
    refine ⟨fun c hc => U c ((Set.Finite.mem_toFinset _).mp hc), fun c hc => paid c _⟩
  have fit : O.larger ⊆ (answers.admission B.answer).ordinary.larger := room.trans B.room
  obtain ⟨N, M, Q', donor, T, upgrade, tail, donorTail, kept, precision, angle, time, advance, geometry⟩ :=
    step Q O side eps state fit siblings (fun i j order hj => state.request.symm ▸ closed i j order (state.request ▸ hj))
      (fun j hj => B.retained j (state.request ▸ hj)) (fun j hj => B.narrowed j (fun h => hj (state.request.symm ▸ h))) le_rfl
  exact ⟨N, M, Q', donor, T, upgrade, tail, donorTail, kept, ⟨precision, angle, time.trans (le_max_right _ _)⟩, advance, geometry⟩

end

set_option maxHeartbeats 6000000 in
/-- At one band, prepare all earlier raw labels before reading any
family at the parent contour. -/
theorem exists_workingEarlier_of_scheduledSelections
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (parent : P.Answer) (p : Fin m) (ell : Space m) (target : ℝ) (hp : p.val + 1 < m)
    (O : OrdinaryRoom n b) (room : O.larger ⊆ (P.working parent).ordinary.larger)
    (eps extra : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (extra0 : ∀ j, 0 < extra j)
    (epsBound : ∀ j ∈ (P.working parent).retainedJoins, eps j ≤ (P.working parent).maximumJoinEpsilon j)
    (joins : (P.working parent).retainedJoins = Finset.univ.filter (· < p))
    (old side power : ℝ) (old0 : 0 ≤ old) (powerLow : 2 < power) (powerHigh : power ≤ V.power)
    (selected : ∀ c ∈ earlierChildSet C p ell target,
      ScheduledPhaseSelection P parent (childRequestAt C (P.working parent) p ell c 1 one_pos))
    (recorded : ∀ c (hc : c ∈ earlierChildSet C p ell target),
      ScheduledCutoffContinuation V near D P (selected c hc).answer)
    (zero : ∀ c ∈ earlierChildSet C p ell target, ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    let R := P.working parent
    ∃ number : ∀ c ∈ earlierChildSet C p ell target, EarlierUpgradeNumbers,
      ∀ Q : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithCharges V near growth O R old side power 0 eps Q →
        ∃ (N : ℕ) (Q' : TerminalWorkingPrefix D p ell) (U : WorkingEarlierUpgrades Q' target),
          WorkingPrefixTail Q Q' N ∧ WindowWorkingPrefixWithCharges V near growth O R old side power 0 eps Q' ∧
          ∀ c (hc : c ∈ earlierChildSet C p ell target), (number c hc).PaysWorking (U c hc) := by
  classical
  dsimp only
  let R := P.working parent
  let ready : TerminalWorkingPrefix D p ell → Prop := WindowWorkingPrefixWithCharges V near growth O R old side power 0 eps
  have before (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  have down (i j : Fin m) (order : i ≤ j) (held : j ∈ R.retainedJoins) : i ∈ R.retainedJoins := by
    rw [joins]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, order.trans_lt (before j held)⟩
  refine exists_working_earlierUpgrades_with_numbers target ready ?_
  intro c hc prior
  let number (t : ℝ) : EarlierUpgradeNumbers :=
    if covered : t ∈ earlierChildSet C p ell c then prior t covered else ⟨1, 1, 0, one_pos, one_pos⟩
  have fresh : p ∉ R.retainedJoins := fun h => lt_irrefl p (before p h)
  let chosen := selected c hc
  obtain ⟨B, answer, _⟩ := ScheduledPhaseSelection.exists_childContourOn V near D P parent p ell c hp chosen
    (cutoffs chosen.answer) eps extra eps0 extra0 epsBound fresh number
  obtain ⟨measured, _, _, _, _, donor⟩ := B.exists_workingDonor
    (answer.symm ▸ recorded c hc) tails regime (zero c hc) O room down
    old side power old0 powerLow powerHigh
  refine ⟨measured, fun Q state U paid => ?_⟩
  have earlier (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : (number t).PaysWorking (U t ht) := by
    simpa only [number, dite_eq_left ht] using paid t ht
  obtain ⟨N, M, Q', _, _, upgrade, tail, _, kept, estimates, _, _⟩ := donor Q state U earlier
  exact ⟨M + N, Q', upgrade, tail, kept, estimates⟩

#print axioms ScheduledPhaseSelection.exists_childContourOn
#print axioms ScheduledChildContour.exists_workingDonor
#print axioms exists_workingEarlier_of_scheduledSelections

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
