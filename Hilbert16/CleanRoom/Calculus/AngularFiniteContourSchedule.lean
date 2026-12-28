import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedCutoffLater
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # The finite request schedule of one negative-label calculation

The old join list, finite demands and ordinary fit determine which
scalar answers are needed. Their contour choices are made later,
using the estimates of the earlier children.
Source: 03-separation.tex:91–112,142–147,1053–1115,1211–1255;
04-calculus.tex:34–77,504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}

/-- The chosen answer pays the finite phase request before specifying
any of the fresh contour angles. -/
structure PreparedPhaseSelection (P : PreparedScalarAnswers carrier Out growth)
    (parent : P.Answer) (ask : PacketRequest m n k b) where
  answer : P.Answer
  paid : PaysFiniteRequest (withPhase ask ((P.working parent).backstep + 1)) (P.working answer)
  extension : LaterRequestExtension (P.working parent) (P.working answer)
  joins : (P.working answer).retainedJoins = ask.retainedJoins
  fit : ask.ordinary.larger ⊆ (P.working answer).ordinary.larger
  ordinary : OrdinaryRoomFits Out ((P.working parent).withRoom ask.ordinary) (P.working answer)

theorem PreparedScalarAnswers.exists_phaseSelection (P : PreparedScalarAnswers carrier Out growth)
    (parent : P.Answer) (ask : PacketRequest m n k b)
    (extension : LaterRequestExtension (P.working parent) ask)
    (fit : OrdinaryRoomFits Out ((P.working parent).withRoom ask.ordinary) ask) :
    Nonempty (PreparedPhaseSelection P parent ask) := by
  obtain ⟨a, paid, held, joins, fits⟩ := P.later parent
    (withPhase ask ((P.working parent).backstep + 1)) (withPhase_later _ extension)
  obtain ⟨room, ordinary⟩ := fits (withPhase_fits _ fit)
  exact ⟨⟨a, paid, held, joins, room, ordinary⟩⟩

namespace PreparedPhaseSelection

variable {P : PreparedScalarAnswers carrier Out growth} {parent : P.Answer}
  {ask : PacketRequest m n k b} (S : PreparedPhaseSelection P parent ask)

theorem refines : ask.Refines (P.working S.answer) :=
  (withPhase_refines ask ((P.working parent).backstep + 1)).trans S.paid.refines

theorem ordinary_eq : (P.working S.answer).ordinary.larger = ask.ordinary.larger :=
  Subset.antisymm S.refines.exceptAngles.larger S.fit

theorem phase : [] ∈ (P.working S.answer).derivatives :=
  S.paid.refines.2.2.1 (Finset.mem_insert_self _ _)

theorem earlier_admission : (P.working parent).backstep < (P.admission S.answer).backstep := by
  have large := (refines_iff.mp S.paid.refines).1.backstep
  change max ask.backstep ((P.working parent).backstep + 1) ≤ (P.working S.answer).backstep at large
  change (P.working parent).backstep < (P.working S.answer).backstep + P.reserve S.answer
  linarith [le_max_right ask.backstep ((P.working parent).backstep + 1), P.reserve_nonnegative S.answer]

/-- At each fresh join take an angle below both the available ceiling
and the angle payable by the earlier sibling estimates. -/
theorem exists_angles (eps extra : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (extra0 : ∀ j, 0 < extra j)
    (epsBound : ∀ j ∈ (P.working parent).retainedJoins, eps j ≤ (P.working parent).maximumJoinEpsilon j) :
    ∃ angle : Fin m → ℝ,
      (∀ j, 0 < angle j ∧ angle j ≤ (P.working S.answer).maximumJoinEpsilon j) ∧
      (∀ j ∈ (P.working parent).retainedJoins, angle j = eps j) ∧
      (∀ j ∉ (P.working parent).retainedJoins, 2 * angle j ≤ eps j ∧ angle j ≤ extra j) := by
  let R := P.working parent
  let W := P.working S.answer
  let angle j := if j ∈ R.retainedJoins then eps j
    else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j)
  have exactCap (j : Fin m) (held : j ∈ R.retainedJoins) : R.maximumJoinEpsilon j = W.maximumJoinEpsilon j :=
    le_antisymm (S.extension.2.1 j held) (S.extension.1.2.2.2.2.2.1 j)
  refine ⟨angle, ?_, ?_, ?_⟩
  · intro j
    by_cases held : j ∈ R.retainedJoins
    · simp only [angle, ite_eq_left held]
      exact ⟨eps0 j, (epsBound j held).trans_eq (exactCap j held)⟩
    · simp only [angle, ite_eq_right held]
      exact ⟨lt_min (lt_min (W.maximumJoinEpsilon_positive j) (half_pos (eps0 j))) (extra0 j),
        (min_le_left _ _).trans (min_le_left _ _)⟩
  · intro j held
    exact ite_eq_left held
  · intro j free
    change j ∉ R.retainedJoins at free
    have small : min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j) ≤ eps j / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    simp only [angle, ite_eq_right free]
    exact ⟨by linarith only [small], min_le_right _ _⟩

end PreparedPhaseSelection

variable (P : PreparedScalarAnswers carrier Out growth)

/-- A finite prefix schedule records the continuation of the selected
exponent as well as a scalar reply for each earlier sibling. -/
inductive PreparedFinitePrefixSchedule (seed : P.Answer) (ell : Space m) :
    (band : Fin m) → P.Answer → Type
  | first (root : PreparedPhaseSelection P seed (firstLeafRootRequest F (P.working seed) ell)) :
      PreparedFinitePrefixSchedule seed ell Out.firstBand root.answer
  | advance {p : Fin m} {parent : P.Answer} (hp : p.val + 1 < m)
      (prefixSchedule : PreparedFinitePrefixSchedule seed ell p parent)
      (earlier : ∀ c ∈ earlierChildSet Out p ell (ell p),
        PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos))
      (along : PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) p ell (ell p) 1 one_pos)) :
      PreparedFinitePrefixSchedule seed ell ⟨p.val + 1, hp⟩ along.answer

set_option maxHeartbeats 6500000 in
/-- Schedule a prefix and all its earlier siblings using only the actual
answers' finite requests and ordinary fits. -/
theorem PreparedScalarAnswers.exists_finitePrefixSchedule (seed : P.Answer) (ν : Retest.FlagExponent m)
    (fits : ChainRootFitsAt Out (P.working seed) ν) (joinless : (P.working seed).retainedJoins = ∅)
    (p : Fin m) :
    let ell := exponentCoordinates m ν
    ∃ parent : P.Answer, (P.working parent).retainedJoins = Finset.univ.filter (· < p) ∧
      (P.working parent).ordinary.larger = (P.working seed).ordinary.larger ∧
      Nonempty (PreparedFinitePrefixSchedule P seed ell p parent) := by
  classical
  dsimp only
  let R := P.working seed
  let ell := exponentCoordinates m ν
  let reach (p : Fin m) := ∃ parent : P.Answer, (P.working parent).retainedJoins = Finset.univ.filter (· < p) ∧
    (P.working parent).ordinary.larger = R.ordinary.larger ∧
    Nonempty (PreparedFinitePrefixSchedule P seed ell p parent)
  have selectChild (parent : P.Answer) (j : Fin m) (hj : j.val + 1 < m)
      (joins : (P.working parent).retainedJoins = Finset.univ.filter (· < j))
      (room : (P.working parent).ordinary.larger = R.ordinary.larger)
      (c : ℝ) (member : c = ell j ∨ c ∈ earlierChildSet Out j ell (ell j)) :
      Nonempty (PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) j ell c 1 one_pos)) := by
    let W := P.working parent
    let ask := childRequestAt Out W j ell c 1 one_pos
    have before (l : Fin m) (held : l ∈ W.retainedJoins) : l < j := by
      rw [joins] at held
      exact (Finset.mem_filter.mp held).2
    have same : W.withRoom ask.ordinary = W := by
      change W.withRoom W.ordinary = W
      cases W
      rfl
    apply P.exists_phaseSelection parent ask (childRequestAt_extension W j ell before c 1 one_pos)
    rw [same]
    exact (fits.2 j hj W (by rw [room]) c member 1 one_pos).1
  have all (r : ℕ) (hr : r < m) : reach ⟨r, hr⟩ := by
    induction r with
    | zero =>
      let ask := firstLeafRootRequest F R ell
      have same : R.withRoom ask.ordinary = R := by
        change R.withRoom R.ordinary = R
        cases R
        rfl
      obtain ⟨root⟩ := P.exists_phaseSelection seed ask (firstLeafRootRequest_extension F R ell)
        (same.symm ▸ firstLeafRootRequest_roomFits R ell fits.1)
      refine ⟨root.answer, ?_, root.ordinary_eq, ?_⟩
      · rw [root.joins, firstLeafRootRequest_joins F R ell, joinless]
        ext j
        simp [Fin.lt_def]
      · have first : Out.firstBand = ⟨0, hr⟩ := Fin.ext Out.firstBand_zero
        rw [← first]
        exact ⟨.first root⟩
    | succ r ih =>
      let j : Fin m := ⟨r, r.lt_succ_self.trans hr⟩
      obtain ⟨parent, joins, room, ⟨schedule⟩⟩ := ih j.isLt
      let earlier (c : ℝ) (hc : c ∈ earlierChildSet Out j ell (ell j)) :=
        Classical.choice (selectChild parent j hr joins room c (Or.inr hc))
      obtain ⟨next⟩ := selectChild parent j hr joins room (ell j) (Or.inl rfl)
      refine ⟨next.answer, ?_, next.ordinary_eq.trans room, ⟨.advance hr schedule earlier next⟩⟩
      rw [next.joins]
      change insert j (P.working parent).retainedJoins = _
      rw [joins]
      ext l
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      change (l = j ∨ l.val < j.val) ↔ l.val < j.val + 1
      constructor
      · rintro (rfl | earlier)
        · exact Nat.lt_succ_self _
        · omega
      · intro earlier
        by_cases last : l.val = j.val
        · exact Or.inl (Fin.ext last)
        · exact Or.inr (by omega)
  exact all p.val p.isLt

#print axioms PreparedScalarAnswers.exists_phaseSelection
#print axioms PreparedPhaseSelection.exists_angles
#print axioms PreparedScalarAnswers.exists_finitePrefixSchedule

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
