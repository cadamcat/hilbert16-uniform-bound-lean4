import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledFinitePhase
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # The finite requests preceding a retained-word calculation

Each node fixes its cutoff answer independently. The whole finite
collection will be restricted to the same ordinary box and the same
join ceilings before any member is read.
Source: `03-separation.tex:91–112,142–147,1053–1115`;
`04-calculus.tex:34–77,223–241,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}

section

variable (P : ScheduledScalarData carrier Out growth)

/-- A finite prefix schedule records the continuation of the selected
exponent as well as a scalar reply for each earlier sibling. -/
inductive FinitePhasePrefix (seed : P.Answer) (ell : Space m) :
    (band : Fin m) → P.Answer → Type
  | first (root : FinitePhase P seed (firstLeafRootRequest F (P.working seed) ell)) :
      FinitePhasePrefix seed ell Out.firstBand root.answer
  | advance {p : Fin m} {parent : P.Answer} (hp : p.val + 1 < m)
      (prefixSchedule : FinitePhasePrefix seed ell p parent)
      (earlier : ∀ c ∈ earlierChildSet Out p ell (ell p),
        FinitePhase P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos))
      (along : FinitePhase P parent (childRequestAt Out (P.working parent) p ell (ell p) 1 one_pos)) :
      FinitePhasePrefix seed ell ⟨p.val + 1, hp⟩ along.answer

end

section

variable {P : ScheduledScalarData carrier Out growth}
  {seed parent : P.Answer} {ell : Space m} {p : Fin m}

/-- The prepared answers at the earlier siblings of one selected step. -/
def FinitePhasePrefix.siblingAnswers {p : Fin m} {parent : P.Answer} {ell : Space m}
    (earlier : ∀ c ∈ earlierChildSet Out p ell (ell p),
      FinitePhase P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos)) :
    Finset P.Answer := by
  classical
  exact ((earlierChildSet_finite Out p ell (ell p)).toFinset.attach).image (fun key =>
    (earlier key.val ((Set.Finite.mem_toFinset _).mp key.property)).answer)

/-- Every working cut used in the scheduled prefix, including its seed. -/
def FinitePhasePrefix.answers : ∀ {j : Fin m} {a : P.Answer},
    FinitePhasePrefix P seed ell j a → Finset P.Answer
  | _, _, .first root => by
      classical
      exact {seed, root.answer}
  | _, _, .advance _ prefixSchedule earlier along => by
      classical
      exact insert along.answer (prefixSchedule.answers ∪ siblingAnswers earlier)

/-- The selected sibling is among the finite answers. -/
theorem FinitePhasePrefix.sibling_mem (p : Fin m) (parent : P.Answer) (ell : Space m)
    (earlier : ∀ c ∈ earlierChildSet Out p ell (ell p),
      FinitePhase P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos))
    {a : ℝ} (member : a ∈ earlierChildSet Out p ell (ell p)) :
    (earlier a member).answer ∈ siblingAnswers earlier := by
  classical
  apply Finset.mem_image.mpr
  let key : (earlierChildSet_finite Out p ell (ell p)).toFinset :=
    ⟨a, (Set.Finite.mem_toFinset _).mpr member⟩
  exact ⟨key, Finset.mem_attach _ _, rfl⟩

theorem FinitePhasePrefix.seed_mem (S : FinitePhasePrefix P seed ell p parent) :
    seed ∈ S.answers := by
  classical
  induction S with
  | first root => simp [FinitePhasePrefix.answers]
  | advance hp previous siblings along ih =>
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ih)))

/-- A negative label uses its prefix schedule and the final finite sweep
through the earlier children. -/
structure FiniteLabelChoices (P : ScheduledScalarData carrier Out growth)
    (seed : P.Answer) (ell : Space m) (p : Fin m) (a : ℝ) where
  parent : P.Answer
  prefixSchedule : FinitePhasePrefix P seed ell p parent
  earlier : ∀ c ∈ earlierChildSet Out p ell a,
    FinitePhase P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos)
  donor : FinitePhase P parent (childRequestAt Out (P.working parent) p ell a 1 one_pos)

namespace FiniteLabelChoices

variable {a : ℝ}

/-- The full finite catalog also includes the siblings at the final
label, where no main exponent is advanced. -/
def answers (S : FiniteLabelChoices P seed ell p a) : Finset P.Answer := by
  classical
  exact insert S.donor.answer (S.prefixSchedule.answers ∪
    (earlierChildSet_finite Out p ell a).toFinset.attach.image
      (fun child => (S.earlier child.val ((Set.Finite.mem_toFinset _).mp child.property)).answer))

theorem prefix_mem (S : FiniteLabelChoices P seed ell p a) {h : P.Answer}
    (used : h ∈ S.prefixSchedule.answers) : h ∈ S.answers := by
  classical
  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl used)))

theorem earlier_mem (S : FiniteLabelChoices P seed ell p a) {c : ℝ}
    (used : c ∈ earlierChildSet Out p ell a) : (S.earlier c used).answer ∈ S.answers := by
  classical
  apply Finset.mem_insert.mpr
  refine Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ?_)))
  let child : (earlierChildSet_finite Out p ell a).toFinset := ⟨c, (Set.Finite.mem_toFinset _).mpr used⟩
  exact ⟨child, Finset.mem_attach _ _, rfl⟩

theorem donor_mem (S : FiniteLabelChoices P seed ell p a) : S.donor.answer ∈ S.answers := by
  classical
  exact Finset.mem_insert_self _ _

theorem seed_mem (S : FiniteLabelChoices P seed ell p a) : seed ∈ S.answers :=
  S.prefix_mem S.prefixSchedule.seed_mem

end FiniteLabelChoices

end

namespace ScheduledScalarData.InitialFits

variable {P : ScheduledScalarData carrier Out growth} (initial : P.InitialFits)

include initial

/-- Select the prefix and all its earlier siblings. A choice can shrink
the box, since the finite intersection will be taken after all choices. -/
theorem selectPrefix (seed : P.Answer) (ell : Space m) (joinless : (P.working seed).retainedJoins = ∅)
    (p : Fin m) :
    ∃ parent : P.Answer, (P.working parent).retainedJoins = Finset.univ.filter (· < p) ∧
      Nonempty (FinitePhasePrefix P seed ell p parent) := by
  classical
  let R := P.working seed
  let reach (p : Fin m) := ∃ parent : P.Answer, (P.working parent).retainedJoins = Finset.univ.filter (· < p) ∧
    Nonempty (FinitePhasePrefix P seed ell p parent)
  have all (r : ℕ) (hr : r < m) : reach ⟨r, hr⟩ := by
    induction r with
    | zero =>
      obtain ⟨root⟩ := ScheduledScalarData.InitialFits.phase initial seed (firstLeafRootRequest F R ell)
        (firstLeafRootRequest_extension F R ell) rfl
      refine ⟨root.answer, ?_, ?_⟩
      · have joins : (P.working root.answer).retainedJoins = R.retainedJoins := root.joins
        rw [joins, joinless]
        ext j
        simp [Fin.lt_def]
      · have first : Out.firstBand = ⟨0, hr⟩ := Fin.ext Out.firstBand_zero
        rw [← first]
        exact ⟨.first root⟩
    | succ r ih =>
      let j : Fin m := ⟨r, r.lt_succ_self.trans hr⟩
      obtain ⟨parent, joins, ⟨schedule⟩⟩ := ih j.isLt
      let W := P.working parent
      have before (l : Fin m) (held : l ∈ W.retainedJoins) : l < j := by
        rw [joins] at held
        exact (Finset.mem_filter.mp held).2
      let select (c : ℝ) := Classical.choice (ScheduledScalarData.InitialFits.phase initial parent (childRequestAt Out W j ell c 1 one_pos)
        (childRequestAt_extension W j ell before c 1 one_pos) rfl)
      let next := select (ell j)
      refine ⟨next.answer, ?_, ⟨.advance hr schedule (fun c _ => select c) next⟩⟩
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

/-- All terminal donors at the selected nonterminal prefix use the
same parent and the same actual old occurrences. -/
theorem label (seed : P.Answer) (ell : Space m) (joinless : (P.working seed).retainedJoins = ∅)
    (p : Fin m) (a : ℝ) : Nonempty (FiniteLabelChoices P seed ell p a) := by
  obtain ⟨parent, joins, ⟨steps⟩⟩ := selectPrefix initial seed ell joinless p
  let R := P.working parent
  have before (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  let select (c : ℝ) := Classical.choice (ScheduledScalarData.InitialFits.phase initial parent (childRequestAt Out R p ell c 1 one_pos)
    (childRequestAt_extension R p ell before c 1 one_pos) rfl)
  exact ⟨⟨parent, steps, fun c _ => select c, select a⟩⟩

#print axioms selectPrefix
#print axioms label

end ScheduledScalarData.InitialFits

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
