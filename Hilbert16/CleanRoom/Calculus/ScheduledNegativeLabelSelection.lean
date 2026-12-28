import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PacketFirstLeafBackgroundRoom
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ScheduledParentEntries
import Hilbert16.CleanRoom.Calculus.ScheduledParentLabels
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarLater
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # The finite choices for a negative label on a scheduled scalar

The first choice is joinless. Each child then reads the same phase
word and requests labels only beyond the held entering bands.
Source: `03-separation.tex:115–147,191–205,1053–1115,1211–1255`;
`04-calculus.tex:34–77,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ} {P : ScheduledScalarData carrier Out growth}

theorem ScheduledPrefix.phase {seed parent : P.Answer} {ell : Space m} {p : Fin m}
    (steps : ScheduledPrefix P seed ell p parent) : [] ∈ (P.working parent).derivatives := by
  cases steps with
  | first root => exact root.phase
  | advance _ _ _ along => exact along.phase

namespace ScheduledScalarData.GuardedLater

variable (service : P.GuardedLater)

include service

theorem exists_phaseSelection
    (parent : P.Answer) (ask : PacketRequest m n k b)
    (extension : LaterRequestExtension (P.working parent) ask)
    (kept : HeldDemandsKept (P.working parent) (withPhase ask ((P.working parent).backstep + 1)))
    (fit : OrdinaryRoomFits Out ((P.working parent).withRoom ask.ordinary) ask)
    (background : BackgroundRoomFits Out ((P.working parent).withRoom ask.ordinary) ask) :
    Nonempty (ScheduledPhaseSelection P parent ask) := by
  obtain ⟨a, paid, held, joins, fits⟩ := service parent
    (withPhase ask ((P.working parent).backstep + 1)) (withPhase_later _ extension) kept
  obtain ⟨room, ordinary⟩ := fits (withPhase_fits _ fit) background
  exact ⟨⟨a, paid, held, joins, room, ordinary⟩⟩

set_option maxHeartbeats 6500000 in
/-- Schedule a prefix and all its earlier siblings using only the actual
answers' finite requests and ordinary fits. -/
theorem exists_finitePrefixSchedule (seed : P.Answer) (ν : Retest.FlagExponent m)
    (fits : ChainRootFitsAt Out (P.working seed) ν)
    (joinless : (P.working seed).retainedJoins = ∅)
    (p : Fin m) :
    let ell := exponentCoordinates m ν
    ∃ parent : P.Answer, (P.working parent).retainedJoins = Finset.univ.filter (· < p) ∧
      (P.working parent).ordinary.larger = (P.working seed).ordinary.larger ∧
      Nonempty (ScheduledPrefix P seed ell p parent) := by
  classical
  dsimp only
  let R := P.working seed
  let ell := exponentCoordinates m ν
  let reach (p : Fin m) := ∃ parent : P.Answer, (P.working parent).retainedJoins = Finset.univ.filter (· < p) ∧
    (P.working parent).ordinary.larger = R.ordinary.larger ∧
    Nonempty (ScheduledPrefix P seed ell p parent)
  have selectChild (parent : P.Answer) (j : Fin m) (hj : j.val + 1 < m)
      (joins : (P.working parent).retainedJoins = Finset.univ.filter (· < j))
      (room : (P.working parent).ordinary.larger = R.ordinary.larger)
      (steps : ScheduledPrefix P seed ell j parent)
      (c : ℝ) (member : c = ell j ∨ c ∈ earlierChildSet Out j ell (ell j)) :
      Nonempty (ScheduledPhaseSelection P parent (childRequestAt Out (P.working parent) j ell c 1 one_pos)) := by
    let W := P.working parent
    let ask := childRequestAt Out W j ell c 1 one_pos
    have before (l : Fin m) (held : l ∈ W.retainedJoins) : l < j := by
      rw [joins] at held
      exact (Finset.mem_filter.mp held).2
    have same : W.withRoom ask.ordinary = W := by
      change W.withRoom W.ordinary = W
      cases W
      rfl
    apply service.exists_phaseSelection parent ask (childRequestAt_extension W j ell before c 1 one_pos)
      (heldDemandsKept_childPhase W j hj ell c _ before steps.phase steps.parents)
    · rw [same]
      exact (fits.2 j hj W (by rw [room]) c member 1 one_pos).1
    · rw [same]
      exact (fits.2 j hj W (by rw [room]) c member 1 one_pos).2
  have all (r : ℕ) (hr : r < m) : reach ⟨r, hr⟩ := by
    induction r with
    | zero =>
      let ask := firstLeafRootRequest F R ell
      have same : R.withRoom ask.ordinary = R := by
        change R.withRoom R.ordinary = R
        cases R
        rfl
      obtain ⟨root⟩ := service.exists_phaseSelection seed ask (firstLeafRootRequest_extension F R ell)
        (HeldDemandsKept.of_joinless joinless)
        (same.symm ▸ firstLeafRootRequest_roomFits R ell fits.1) (by
          intro l sign label last added
          rcases added with ⟨t, h, fresh, _⟩ | ⟨u, h, fresh, _⟩ | ⟨t, h, fresh, _⟩ |
            ⟨_, _, ⟨_, u, h, fresh, _⟩, _⟩
          · exact (fresh h).elim
          · exact (fresh h).elim
          · exact (fresh h).elim
          · exact (fresh h).elim)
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
        Classical.choice (selectChild parent j hr joins room schedule c (Or.inr hc))
      obtain ⟨next⟩ := selectChild parent j hr joins room schedule (ell j) (Or.inl rfl)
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

set_option maxHeartbeats 6500000 in
/-- Select all the answers through the final donor, before the family
and the numerical contour choices. -/
theorem exists_negativeLabelSchedule (seed : P.Answer) (ν : Retest.FlagExponent m)
    (fits : ChainRootFitsAt Out (P.working seed) ν)
    (joinless : (P.working seed).retainedJoins = ∅)
    (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (member : a ∈ earlierChildSet Out p (exponentCoordinates m ν) (exponentCoordinates m ν p)) :
    Nonempty (ScheduledNegativeLabel P seed (exponentCoordinates m ν) p a) := by
  let ell := exponentCoordinates m ν
  obtain ⟨parent, joins, room, ⟨prefixSchedule⟩⟩ := service.exists_finitePrefixSchedule seed ν fits joinless p
  let R := P.working parent
  have previous (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  have chooseAt (c : ℝ) (used : c ∈ earlierChildSet Out p ell (ell p)) :
      Nonempty (ScheduledPhaseSelection P parent (childRequestAt Out R p ell c 1 one_pos)) := by
    let ask := childRequestAt Out R p ell c 1 one_pos
    have same : R.withRoom ask.ordinary = R := by
      change R.withRoom R.ordinary = R
      cases R
      rfl
    apply service.exists_phaseSelection parent ask (childRequestAt_extension R p ell previous c 1 one_pos)
      (heldDemandsKept_childPhase R p hp ell c _ previous prefixSchedule.phase prefixSchedule.parents)
    · rw [same]
      exact (fits.2 p hp R (by rw [room]) c (Or.inr used) 1 one_pos).1
    · rw [same]
      exact (fits.2 p hp R (by rw [room]) c (Or.inr used) 1 one_pos).2
  obtain ⟨donor⟩ := chooseAt a member
  refine ⟨⟨parent, prefixSchedule, fun c used => Classical.choice (chooseAt c ?_), donor⟩⟩
  exact ⟨used.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp used.2).trans (Set.mem_Iio.mp member.2))⟩

#print axioms exists_phaseSelection
#print axioms exists_finitePrefixSchedule
#print axioms exists_negativeLabelSchedule

end ScheduledScalarData.GuardedLater

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
