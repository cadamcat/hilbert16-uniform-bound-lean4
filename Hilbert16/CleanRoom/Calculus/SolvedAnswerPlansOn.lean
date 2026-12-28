import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SolvedAnswerOn
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The solved answer on a prepared reading family

The chosen old answer pays the new finite items before a family is
admitted to the request. The reply uses the same canonical cuts on
its literal reading family.
Source: `03-separation.tex:91–112,1107–1115`; `04-calculus.tex:34–77,280–313`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q)

/-- The initial plan serves admitted families at the chosen reading request. -/
theorem solved_initialOn [NeZero v] {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : (fun j => (b j : ℂ)) ∈ near)
    {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (Admitted : A₀.Answer → {c : PacketRequest m n k b} → {ι : Type} → ControlledPacketTests F b c ι → Prop)
    (estimates : SolvedEstimatesOn A₀ X V' branch near g' kept Admitted False) (lists : Fin v → ItemDomainLists m n b)
    (background : ∀ (e : Fin v) (c Wi : PacketRequest m n k b),
      OrdinaryRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary)
        { c.withItems Wi with ordinaryDomainRequirements := [] } →
      BackgroundRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary) (c.withItems Wi))
    (reserve : PacketRequest m (n + q) k (Fin.append b u) → ℝ) (nonnegative : ∀ Q, 0 ≤ reserve Q)
    (R : PacketRequest m n k b) : ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw, R.SameItems Rw → ∃ room : Set (ComplexSpace n), IsOpen room ∧ (fun j => (b j : ℂ)) ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b, ∃ oldClass : PacketRequest m (n + q) k (Fin.append b u),
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (a : SolvedAnswerOn A₀ X V' branch g' lists near kept Admitted) (W : PacketRequest m n k b), univ ⊆ a.part ∧
        (∀ e, a.working.member e = W) ∧ LaterRequestExtension R' W ∧ W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
        W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W ∧ a.working.controls.backstep = R'.backstep ∧
          R'.backstep + reserve oldClass < (A₀.working a.old).controls.backstep ∧
          oldClass.SameBeforeCeiling ((A₀.working a.old).member 0) ∧ (A₀.working a.old).controls.safeIntervalLength ≤ 1 :=
  solved_initial_reserved_of_build A₀ X opened contains lists
    (Answer := SolvedAnswerOn A₀ X V' branch g' lists near kept Admitted)
    (fun a => a.old) (fun a => a.working) (fun a => a.part)
    (fun items => exists_solvedAnswerOn A₀ X V' branch Admitted estimates lists background items univ)
    reserve nonnegative R

/-- The later plan keeps the original join and ordinary room receipts. -/
theorem solved_laterOn {near : Set (ComplexSpace n)} {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (Admitted : A₀.Answer → {c : PacketRequest m n k b} → {ι : Type} → ControlledPacketTests F b c ι → Prop)
    (estimates : SolvedEstimatesOn A₀ X V' branch near g' kept Admitted False)
    (a : SolvedAnswerOn A₀ X V' branch g' (solvedLists X kept) near kept Admitted) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (reserve : ℝ) (nonnegative : 0 ≤ reserve) (nonempty : P.Nonempty) (on : P ⊆ a.part) (later : ∀ e ∈ P, LaterRequestExtension (a.working.member e) (R.member e)) :
    ∃ a' : SolvedAnswerOn A₀ X V' branch g' (solvedLists X kept) near kept Admitted, P ⊆ a'.part ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) (a'.working.member e) ∧
        LaterRequestExtension (a.working.member e) (a'.working.member e)) ∧
      a'.working.controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (R.member e)) →
        R.controls.ordinary.larger ⊆ a'.working.controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
          (a'.working.member e)) ∧ a'.working.controls.backstep = R.controls.backstep ∧
      R.controls.backstep + reserve < (A₀.working a'.old).controls.backstep ∧
      (A₀.working a'.old).controls.safeIntervalLength ≤ 1 := by
  obtain ⟨need, level, powers, holds, pay⟩ := exists_solvedAnswerOn A₀ X V' branch Admitted estimates (solvedLists X kept) (solvedLists_background_fits X kept)
    (fun e => closeChildren (X.atom (solvedLists X kept) e).core (R.items e)) P
  obtain ⟨a', part, pays, joins, room, _, _, _, backstep, early, length⟩ := solved_laterAt_of_build A₀ X
    (Answer := SolvedAnswerOn A₀ X V' branch g' (solvedLists X kept) near kept Admitted)
    (fun result => result.toSolvedAnswerPlan) a.toSolvedAnswerPlan P R nonempty on later _
    (fun _ _ => rfl) need level powers holds pay reserve nonnegative
    (fun a₀ => max (A₀.working a₀).controls.jetOrder (A₀.working a₀).controls.taylorOrder)
    (fun R₀ _ _ _ _ laterOld => by
      obtain ⟨a₀', on', pays', joins', kept'⟩ := A₀.later a.old univ R₀ ⟨nonempty.some, mem_univ _⟩ a.on laterOld
      exact ⟨a₀', on', pays', joins', kept', le_max_left _ _, le_max_right _ _⟩)
  exact ⟨a', part, pays, joins, room, backstep, early, length⟩

/-- The order bound of the later plans at the selected reserve. -/
theorem solved_laterBoundedOn {near : Set (ComplexSpace n)} {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (Admitted : A₀.Answer → {c : PacketRequest m n k b} → {ι : Type} → ControlledPacketTests F b c ι → Prop)
    (estimates : SolvedEstimatesOn A₀ X V' branch near g' kept Admitted False)
    (a : SolvedAnswerOn A₀ X V' branch g' (solvedLists X kept) near kept Admitted) (P : Set (Fin v)) (nonempty : P.Nonempty)
    (on : P ⊆ a.part) (empty : a.working.controls.retainedJoins = ∅)
    (reserve : ℝ) (nonnegative : 0 ≤ reserve) (R₀ : ListRequest m n k v b) (T : ℕ) :
    ∃ bound : ℕ, ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
      (∀ e ∈ P, LaterRequestExtension (a.working.member e) (R.member e)) →
      ∃ a' : SolvedAnswerOn A₀ X V' branch g' (solvedLists X kept) near kept Admitted, P ⊆ a'.part ∧
        (∀ e ∈ P, PaysFiniteRequest (R.member e) (a'.working.member e) ∧
          LaterRequestExtension (a.working.member e) (a'.working.member e)) ∧
        a'.working.controls.retainedJoins = R.controls.retainedJoins ∧
        ((∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core ((a.working.member e).withRoom R.controls.ordinary)
            (R.member e)) →
          R.controls.ordinary.larger ⊆ a'.working.controls.ordinary.larger ∧
          ∀ e ∈ P, OrdinaryRoomFits (X.atom (solvedLists X kept) e).core
            ((a.working.member e).withRoom R.controls.ordinary) (a'.working.member e)) ∧
        a'.working.controls.jetOrder ≤ bound ∧ a'.working.controls.taylorOrder ≤ bound := by
  classical
  let items : Fin v → PacketRequest m n k b := fun e => closeChildren (X.atom (solvedLists X kept) e).core (R₀.items e)
  obtain ⟨need, level, powers, holds, pay⟩ := exists_solvedAnswerOn A₀ X V' branch Admitted estimates (solvedLists X kept) (solvedLists_background_fits X kept) items P
  let O := (A₀.working a.old).controls
  let template : ListRequest m (n + q) k v (Fin.append b u) :=
    ⟨{ O with retainedJoins := R₀.controls.retainedJoins }, fun x => joinDemands (need x) (joinDemands
      { PacketRequest.empty O.ordinary with
        labels := kept.askedLabels items P x
        domainUses := kept.askedUses items P x
        transitions := kept.askedTransitions items P x
        ordinaryDomainRequirements := (kept.askedRadii items P x).map (Metric.ball (germPoint b u)) }
      ((A₀.working a.old).items x))⟩
  have emptyO : O.retainedJoins = ∅ := a.joins.trans empty
  obtain ⟨B, bounded⟩ := A₀.later_bounded a.old univ ⟨nonempty.some, mem_univ _⟩ a.on emptyO template
    (max (max O.jetOrder level) (max O.taylorOrder level))
  refine ⟨max T (pay B).choose, fun R joins same orderJ orderT later => ?_⟩
  obtain ⟨a', part, pays, joinsA, room, a₀, boundJ, boundT, _, _, _⟩ := solved_laterAt_of_build A₀ X
    (Answer := SolvedAnswerOn A₀ X V' branch g' (solvedLists X kept) near kept Admitted)
    (fun result => result.toSolvedAnswerPlan) a.toSolvedAnswerPlan P R nonempty on
    later items (fun e he => by simp only [items, same e he]) need level powers holds pay reserve nonnegative (fun _ => B)
    (fun R₁ joins₁ items₁ jet₁ taylor₁ later₁ => by
      obtain ⟨a₀', on', pays', joins', kept', jet', taylor'⟩ := bounded R₁ (joins₁.trans joins) (fun x _ => items₁ x)
        (jet₁.trans (le_max_left _ _)) (taylor₁.trans (le_max_right _ _)) later₁
      exact ⟨a₀', on', pays', joins', kept', jet', taylor'⟩)
  exact ⟨a', part, pays, joinsA, room, boundJ.trans (max_le_max orderJ le_rfl), boundT.trans (max_le_max orderT le_rfl)⟩

#print axioms solved_initialOn
#print axioms solved_laterOn
#print axioms solved_laterBoundedOn

end Hilbert16.CleanRoom.Series
