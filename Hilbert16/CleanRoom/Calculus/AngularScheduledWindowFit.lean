import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.CleanRoom.Calculus.AngularFiniteContourSchedule
import Hilbert16.CleanRoom.Calculus.AngularFiniteWindowFit
/-! # The common window of a scheduled calculation

One finite set contains the seed, its root, the main continuation
at each preceding band, all its earlier siblings, and the final
label donor. Their largest order determines the common window.
Source: 03-separation.tex:91–112,142–147,191–205,1053–1115;
04-calculus.tex:34–77,199–241,504–537,795–817.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ} {P : PreparedScalarAnswers carrier Out growth}
  {seed parent : P.Answer} {ell : Space m} {p : Fin m}

/-- The prepared answers at the earlier siblings of one selected step. -/
def PreparedFinitePrefixSchedule.siblingAnswers {p : Fin m} {parent : P.Answer} {ell : Space m}
    (earlier : ∀ c ∈ earlierChildSet Out p ell (ell p),
      PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos)) :
    Finset P.Answer := by
  classical
  exact ((earlierChildSet_finite Out p ell (ell p)).toFinset.attach).image (fun key =>
    (earlier key.val ((Set.Finite.mem_toFinset _).mp key.property)).answer)

/-- Every working cut used in the scheduled prefix, including its seed. -/
def PreparedFinitePrefixSchedule.answers : ∀ {j : Fin m} {a : P.Answer},
    PreparedFinitePrefixSchedule P seed ell j a → Finset P.Answer
  | _, _, .first root => by
      classical
      exact {seed, root.answer}
  | _, _, .advance _ prefixSchedule earlier along => by
      classical
      exact insert along.answer (prefixSchedule.answers ∪ siblingAnswers earlier)

/-- The selected sibling is among the finite answers. -/
theorem PreparedFinitePrefixSchedule.sibling_mem (p : Fin m) (parent : P.Answer) (ell : Space m)
    (earlier : ∀ c ∈ earlierChildSet Out p ell (ell p),
      PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos))
    {a : ℝ} (member : a ∈ earlierChildSet Out p ell (ell p)) :
    (earlier a member).answer ∈ siblingAnswers earlier := by
  classical
  apply Finset.mem_image.mpr
  let key : (earlierChildSet_finite Out p ell (ell p)).toFinset :=
    ⟨a, (Set.Finite.mem_toFinset _).mpr member⟩
  exact ⟨key, Finset.mem_attach _ _, rfl⟩

/-- A negative label uses its prefix schedule and the final finite sweep
through the earlier children. -/
structure PreparedNegativeLabelSchedule (P : PreparedScalarAnswers carrier Out growth)
    (seed : P.Answer) (ell : Space m) (p : Fin m) (a : ℝ) where
  parent : P.Answer
  prefixSchedule : PreparedFinitePrefixSchedule P seed ell p parent
  earlier : ∀ c ∈ earlierChildSet Out p ell a,
    PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos)
  donor : PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) p ell a 1 one_pos)

namespace PreparedNegativeLabelSchedule

variable {a : ℝ}

/-- The full finite catalog also includes the siblings at the final
label, where no main exponent is advanced. -/
def answers (S : PreparedNegativeLabelSchedule P seed ell p a) : Finset P.Answer := by
  classical
  exact insert S.donor.answer (S.prefixSchedule.answers ∪
    (earlierChildSet_finite Out p ell a).toFinset.attach.image
      (fun child => (S.earlier child.val ((Set.Finite.mem_toFinset _).mp child.property)).answer))

theorem prefix_mem (S : PreparedNegativeLabelSchedule P seed ell p a) {h : P.Answer}
    (used : h ∈ S.prefixSchedule.answers) : h ∈ S.answers := by
  classical
  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl used)))

theorem earlier_mem (S : PreparedNegativeLabelSchedule P seed ell p a) {c : ℝ}
    (used : c ∈ earlierChildSet Out p ell a) : (S.earlier c used).answer ∈ S.answers := by
  classical
  apply Finset.mem_insert.mpr
  refine Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ?_)))
  let child : (earlierChildSet_finite Out p ell a).toFinset := ⟨c, (Set.Finite.mem_toFinset _).mpr used⟩
  exact ⟨child, Finset.mem_attach _ _, rfl⟩

theorem donor_mem (S : PreparedNegativeLabelSchedule P seed ell p a) : S.donor.answer ∈ S.answers := by
  classical
  exact Finset.mem_insert_self _ _

end PreparedNegativeLabelSchedule

set_option maxHeartbeats 6500000 in
/-- Select all the answers through the final donor, before the family
and the numerical contour choices. -/
theorem PreparedScalarAnswers.exists_negativeLabelSchedule (seed : P.Answer) (ν : Retest.FlagExponent m)
    (fits : ChainRootFitsAt Out (P.working seed) ν) (joinless : (P.working seed).retainedJoins = ∅)
    (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (member : a ∈ earlierChildSet Out p (exponentCoordinates m ν) (exponentCoordinates m ν p)) :
    Nonempty (PreparedNegativeLabelSchedule P seed (exponentCoordinates m ν) p a) := by
  let ell := exponentCoordinates m ν
  obtain ⟨parent, joins, room, ⟨prefixSchedule⟩⟩ := P.exists_finitePrefixSchedule seed ν fits joinless p
  let R := P.working parent
  have previous (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  have chooseAt (c : ℝ) (used : c ∈ earlierChildSet Out p ell (ell p)) :
      Nonempty (PreparedPhaseSelection P parent (childRequestAt Out R p ell c 1 one_pos)) := by
    let ask := childRequestAt Out R p ell c 1 one_pos
    have same : R.withRoom ask.ordinary = R := by
      change R.withRoom R.ordinary = R
      cases R
      rfl
    apply P.exists_phaseSelection parent ask (childRequestAt_extension R p ell previous c 1 one_pos)
    rw [same]
    exact (fits.2 p hp R (by rw [room]) c (Or.inr used) 1 one_pos).1
  obtain ⟨donor⟩ := chooseAt a member
  refine ⟨⟨parent, prefixSchedule, fun c used => Classical.choice (chooseAt c ?_), donor⟩⟩
  exact ⟨used.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp used.2).trans (Set.mem_Iio.mp member.2))⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
