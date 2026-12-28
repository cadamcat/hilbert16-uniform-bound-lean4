import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # Phase choices of a finite negative-label calculation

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

/-- The chosen answer pays the finite phase request before specifying
any of the fresh contour angles. -/
structure ScheduledPhaseSelection (P : ScheduledScalarData carrier Out growth)
    (parent : P.Answer) (ask : PacketRequest m n k b) where
  answer : P.Answer
  paid : PaysFiniteRequest (withPhase ask ((P.working parent).backstep + 1)) (P.working answer)
  extension : LaterRequestExtension (P.working parent) (P.working answer)
  joins : (P.working answer).retainedJoins = ask.retainedJoins
  fit : ask.ordinary.larger ⊆ (P.working answer).ordinary.larger
  ordinary : OrdinaryRoomFits Out ((P.working parent).withRoom ask.ordinary) (P.working answer)

namespace ScheduledPhaseSelection

variable {P : ScheduledScalarData carrier Out growth} {parent : P.Answer}
  {ask : PacketRequest m n k b} (S : ScheduledPhaseSelection P parent ask)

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

end ScheduledPhaseSelection

section

variable (P : ScheduledScalarData carrier Out growth)

/-- A finite prefix schedule records the continuation of the selected
exponent as well as a scalar reply for each earlier sibling. -/
inductive ScheduledPrefix (seed : P.Answer) (ell : Space m) :
    (band : Fin m) → P.Answer → Type
  | first (root : ScheduledPhaseSelection P seed (firstLeafRootRequest F (P.working seed) ell)) :
      ScheduledPrefix seed ell Out.firstBand root.answer
  | advance {p : Fin m} {parent : P.Answer} (hp : p.val + 1 < m)
      (prefixSchedule : ScheduledPrefix seed ell p parent)
      (earlier : ∀ c ∈ earlierChildSet Out p ell (ell p),
        ScheduledPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos))
      (along : ScheduledPhaseSelection P parent (childRequestAt Out (P.working parent) p ell (ell p) 1 one_pos)) :
      ScheduledPrefix seed ell ⟨p.val + 1, hp⟩ along.answer

end

section

variable {P : ScheduledScalarData carrier Out growth}
  {seed parent : P.Answer} {ell : Space m} {p : Fin m}

/-- The prepared answers at the earlier siblings of one selected step. -/
def ScheduledPrefix.siblingAnswers {p : Fin m} {parent : P.Answer} {ell : Space m}
    (earlier : ∀ c ∈ earlierChildSet Out p ell (ell p),
      ScheduledPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos)) :
    Finset P.Answer := by
  classical
  exact ((earlierChildSet_finite Out p ell (ell p)).toFinset.attach).image (fun key =>
    (earlier key.val ((Set.Finite.mem_toFinset _).mp key.property)).answer)

/-- Every working cut used in the scheduled prefix, including its seed. -/
def ScheduledPrefix.answers : ∀ {j : Fin m} {a : P.Answer},
    ScheduledPrefix P seed ell j a → Finset P.Answer
  | _, _, .first root => by
      classical
      exact {seed, root.answer}
  | _, _, .advance _ prefixSchedule earlier along => by
      classical
      exact insert along.answer (prefixSchedule.answers ∪ siblingAnswers earlier)

/-- The selected sibling is among the finite answers. -/
theorem ScheduledPrefix.sibling_mem (p : Fin m) (parent : P.Answer) (ell : Space m)
    (earlier : ∀ c ∈ earlierChildSet Out p ell (ell p),
      ScheduledPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos))
    {a : ℝ} (member : a ∈ earlierChildSet Out p ell (ell p)) :
    (earlier a member).answer ∈ siblingAnswers earlier := by
  classical
  apply Finset.mem_image.mpr
  let key : (earlierChildSet_finite Out p ell (ell p)).toFinset :=
    ⟨a, (Set.Finite.mem_toFinset _).mpr member⟩
  exact ⟨key, Finset.mem_attach _ _, rfl⟩

theorem ScheduledPrefix.seed_mem (S : ScheduledPrefix P seed ell p parent) :
    seed ∈ S.answers := by
  classical
  induction S with
  | first root => simp [ScheduledPrefix.answers]
  | advance hp previous siblings along ih =>
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ih)))

/-- A negative label uses its prefix schedule and the final finite sweep
through the earlier children. -/
structure ScheduledNegativeLabel (P : ScheduledScalarData carrier Out growth)
    (seed : P.Answer) (ell : Space m) (p : Fin m) (a : ℝ) where
  parent : P.Answer
  prefixSchedule : ScheduledPrefix P seed ell p parent
  earlier : ∀ c ∈ earlierChildSet Out p ell a,
    ScheduledPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos)
  donor : ScheduledPhaseSelection P parent (childRequestAt Out (P.working parent) p ell a 1 one_pos)

namespace ScheduledNegativeLabel

variable {a : ℝ}

/-- The full finite catalog also includes the siblings at the final
label, where no main exponent is advanced. -/
def answers (S : ScheduledNegativeLabel P seed ell p a) : Finset P.Answer := by
  classical
  exact insert S.donor.answer (S.prefixSchedule.answers ∪
    (earlierChildSet_finite Out p ell a).toFinset.attach.image
      (fun child => (S.earlier child.val ((Set.Finite.mem_toFinset _).mp child.property)).answer))

theorem prefix_mem (S : ScheduledNegativeLabel P seed ell p a) {h : P.Answer}
    (used : h ∈ S.prefixSchedule.answers) : h ∈ S.answers := by
  classical
  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl used)))

theorem earlier_mem (S : ScheduledNegativeLabel P seed ell p a) {c : ℝ}
    (used : c ∈ earlierChildSet Out p ell a) : (S.earlier c used).answer ∈ S.answers := by
  classical
  apply Finset.mem_insert.mpr
  refine Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ?_)))
  let child : (earlierChildSet_finite Out p ell a).toFinset := ⟨c, (Set.Finite.mem_toFinset _).mpr used⟩
  exact ⟨child, Finset.mem_attach _ _, rfl⟩

theorem donor_mem (S : ScheduledNegativeLabel P seed ell p a) : S.donor.answer ∈ S.answers := by
  classical
  exact Finset.mem_insert_self _ _

theorem seed_mem (S : ScheduledNegativeLabel P seed ell p a) : seed ∈ S.answers :=
  S.prefix_mem S.prefixSchedule.seed_mem

end ScheduledNegativeLabel

end

#print axioms ScheduledPhaseSelection.exists_angles
#print axioms ScheduledNegativeLabel.answers

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
