import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedCappedOldAnswerClass
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedInitialFitted
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # The initial selector of the prepared fitted solve -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswers (V.restrict frameCut) old g) {G : LiftedImplicitGraph S R B}
  {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v)

local notation "lists" => solvedLists (X.withOperandRoot true) kept

/-- The selected answer retains its fitted neighbourhood. -/
abbrev SelectedNativeFittedAnswer :=
  Σ near : {U : Set (ComplexSpace n) // IsOpen U ∧ Blueprint.complexify b ∈ U},
    PreparedFittedSolvedAnswer law X V' g' kept near.1

/-- The finite old demands and the construction of their solved reply
at a numerical working answer of the selected class. -/
def NativeFittedCentralInitialConstructionAt
    (marginOf : ∀ {near}, PreparedFittedSolvedAnswer law X V' g' kept near → ℝ) : Prop :=
  ∀ items : Fin v → PacketRequest m n k b,
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
      (∀ x, kept.Holds items univ x (need x)) ∧
      ∀ (bound : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)),
        ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (cap : Fin m → ℝ) (reserve : ℝ),
          IsOpen near ∧ Blueprint.complexify b ∈ near ∧ (∀ j, 0 < cap j) ∧ 0 ≤ reserve ∧
          ∀ a₀ : law.Answer, law.On a₀ univ → Contains (law.working a₀) need univ level powers →
            (law.working a₀).controls.jetOrder ≤ bound → (law.working a₀).controls.taylorOrder ≤ bound →
            model.SameBeforeCeiling ((law.working a₀).controls.withItems model) →
            (law.working a₀).controls.safeIntervalLength ≤ 1 →
            (∀ j, (law.working a₀).controls.maximumJoinEpsilon j ≤ cap j) →
            ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (law.working a₀).controls side jets c →
              c.backstep + reserve < (law.working a₀).controls.backstep →
              ∀ (_ : ∀ e ∈ univ, ClosedItems ((X.withOperandRoot true).atom lists e).core (items e))
                (_ : ∀ e ∈ univ, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger →
                  t ∈ ((X.withOperandRoot true).atom lists e).core.ordinaryDomain)
                (_ : ∀ e ∈ univ, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core (PacketRequest.empty c.ordinary)
                  { c.withItems (items e) with ordinaryDomainRequirements := [] })
                (_ : ∀ e ∈ univ, RoomInRequirements (c.withItems (items e))) (_ : law.On a₀ univ)
                (_ : (law.working a₀).controls.retainedJoins = c.retainedJoins)
                (_ : ∀ x I, kept.Asked items univ x I → I.In ((law.working a₀).items x)),
              ∃ a : PreparedFittedSolvedAnswer law X V' g' kept near,
                a.old = a₀ ∧ a.working = ⟨c, items⟩ ∧ a.part = univ ∧ marginOf a = reserve

/-- The selected old clock funds the entire outgoing admission reserve. -/
def NativeFittedCentralInitialConstruction : Prop :=
  NativeFittedCentralInitialConstructionAt law X V' g' kept (fun a => a.reserve)

/-- The initial selector keeps one ordinary box and one working class
before the numerical controls. Its angles are paid at the retained joins
of the finite derivative request.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77`. -/
theorem exists_selectedNativeFittedInitialClassWithMargin [NeZero v] (short : law.ShortWindows)
    (marginOf : ∀ {near}, PreparedFittedSolvedAnswer law X V' g' kept near → ℝ)
    (build : NativeFittedCentralInitialConstructionAt law X V' g' kept marginOf)
    (R : PacketRequest m n k b) :
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧
      ∀ Rw : PacketRequest m n k b, R.SameItems Rw →
        ∃ (wordCap : Fin m → ℝ), (∀ j, 0 < wordCap j) ∧
          ∃ (room : Set (ComplexSpace n)), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
            ∃ (bound : ℕ) (model : PacketRequest m n k b),
              ∀ R' : PacketRequest m n k b, Rw.SameBeforeCeiling R' →
                (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ min (ceiling j) (wordCap j)) →
                ∃ (a : SelectedNativeFittedAnswer law X V' g' kept) (W : PacketRequest m n k b),
                  univ ⊆ a.2.part ∧ (∀ e, a.2.working.member e = W) ∧ LaterRequestExtension R' W ∧
                  W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
                  W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ model.SameBeforeCeiling W ∧
                  a.2.working.controls.backstep = R'.backstep ∧
                  R'.backstep + marginOf a.2 < (law.working a.2.old).controls.backstep ∧
                  (law.working a.2.old).controls.safeIntervalLength ≤ 1 := by
  exact
    solved_initialFitted_of_cappedSelection (V := V) (frameCut := frameCut) X law.working law.On law.good
      (law.initialCappedClass short) true (kept := kept) lists
      (Answer := SelectedNativeFittedAnswer law X V' g' kept)
      (fun a => a.2.old) (fun a => a.2.working) (fun a => a.2.part) (fun a => marginOf a.2)
      (fun items => by
        obtain ⟨need, level, powers, holds, pay⟩ := build items
        refine ⟨need, level, powers, holds, fun B model => ?_⟩
        obtain ⟨near, jets, cap, reserve, opened, germ, cap0, reserve0, solve⟩ := pay B model
        refine ⟨near, jets, cap, reserve, opened, germ, cap0, reserve0, fun a₀ on contains orderJ orderT cls safe capped => ?_⟩
        obtain ⟨side, later⟩ := solve a₀ on contains orderJ orderT cls safe capped
        refine ⟨side, fun c follows clock closed ordinary fits roomIn onU joins asked => ?_⟩
        obtain ⟨a, proofs⟩ := later c follows clock closed ordinary fits roomIn onU joins asked
        exact ⟨⟨⟨near, opened, germ⟩, a⟩, proofs⟩) R

/-- The initial selector keeps one ordinary box and one working class
before the numerical controls. Its angles are paid at the retained joins
of the finite derivative request.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77`. -/
theorem exists_selectedNativeFittedInitialClass [NeZero v] (short : law.ShortWindows)
    (build : NativeFittedCentralInitialConstruction law X V' g' kept)
    (R : PacketRequest m n k b) :
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧
      ∀ Rw : PacketRequest m n k b, R.SameItems Rw →
        ∃ (wordCap : Fin m → ℝ), (∀ j, 0 < wordCap j) ∧
          ∃ (room : Set (ComplexSpace n)), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
            ∃ (bound : ℕ) (model : PacketRequest m n k b),
              ∀ R' : PacketRequest m n k b, Rw.SameBeforeCeiling R' →
                (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ min (ceiling j) (wordCap j)) →
                ∃ (a : SelectedNativeFittedAnswer law X V' g' kept) (W : PacketRequest m n k b),
                  univ ⊆ a.2.part ∧ (∀ e, a.2.working.member e = W) ∧ LaterRequestExtension R' W ∧
                  W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
                  W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ model.SameBeforeCeiling W ∧
                  a.2.working.controls.backstep = R'.backstep ∧
                  R'.backstep + a.2.reserve < (law.working a.2.old).controls.backstep ∧
                  (law.working a.2.old).controls.safeIntervalLength ≤ 1 :=
  exists_selectedNativeFittedInitialClassWithMargin law X V' g' kept short (fun a => a.reserve) build R

/-- Before the first join, the initial selector pays every numerical request
in the fixed word class.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77`. -/
theorem selectedNativeFittedInitial_joinlessWithMargin [NeZero v] (short : law.ShortWindows)
    (marginOf : ∀ {near}, PreparedFittedSolvedAnswer law X V' g' kept near → ℝ)
    (build : NativeFittedCentralInitialConstructionAt law X V' g' kept marginOf)
    (R : PacketRequest m n k b) (empty : R.retainedJoins = ∅) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw : PacketRequest m n k b, R.SameItems Rw →
        ∃ room : Set (ComplexSpace n), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
          ∃ (bound : ℕ) (model : PacketRequest m n k b),
            ∀ R' : PacketRequest m n k b, Rw.SameBeforeCeiling R' →
              (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
              ∃ (a : SelectedNativeFittedAnswer law X V' g' kept) (W : PacketRequest m n k b),
                univ ⊆ a.2.part ∧ (∀ e, a.2.working.member e = W) ∧ LaterRequestExtension R' W ∧
                W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
                W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ model.SameBeforeCeiling W := by
  obtain ⟨ceiling, positive, word⟩ := exists_selectedNativeFittedInitialClassWithMargin law X V' g' kept short marginOf build R
  refine ⟨ceiling, positive, fun Rw items => ?_⟩
  obtain ⟨_, _, room, opened, germ, bound, model, select⟩ := word Rw items
  refine ⟨room, opened, germ, bound, model, fun R' same _ => ?_⟩
  have none : R'.retainedJoins = ∅ := same.retainedJoins.trans (items.retainedJoins.trans empty)
  obtain ⟨a, W, on, members, paid, joins, fit, jet, taylor, cls, _⟩ :=
    select R' same (fun j hj => by rw [none] at hj; exact (Finset.notMem_empty j hj).elim)
  exact ⟨a, W, on, members, paid, joins, fit, jet, taylor, cls⟩

/-- Before the first join, the initial selector pays every numerical request
in the fixed word class.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77`. -/
theorem selectedNativeFittedInitial_joinless [NeZero v] (short : law.ShortWindows)
    (build : NativeFittedCentralInitialConstruction law X V' g' kept)
    (R : PacketRequest m n k b) (empty : R.retainedJoins = ∅) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw : PacketRequest m n k b, R.SameItems Rw →
        ∃ room : Set (ComplexSpace n), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
          ∃ (bound : ℕ) (model : PacketRequest m n k b),
            ∀ R' : PacketRequest m n k b, Rw.SameBeforeCeiling R' →
              (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
              ∃ (a : SelectedNativeFittedAnswer law X V' g' kept) (W : PacketRequest m n k b),
                univ ⊆ a.2.part ∧ (∀ e, a.2.working.member e = W) ∧ LaterRequestExtension R' W ∧
                W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
                W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ model.SameBeforeCeiling W :=
  selectedNativeFittedInitial_joinlessWithMargin law X V' g' kept short (fun a => a.reserve) build R empty

/-- One fixed finite request selects its actual reserved answer of the
whole solved list. The request keeps its joins and is paid at the
angles of its finite prepared calculation.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77`.
-/
theorem exists_selectedNativeFittedInitialWithMargin [NeZero v] (short : law.ShortWindows)
    (marginOf : ∀ {near}, PreparedFittedSolvedAnswer law X V' g' kept near → ℝ)
    (build : NativeFittedCentralInitialConstructionAt law X V' g' kept marginOf)
    (R : PacketRequest m n k b) :
    ∃ (near : Set (ComplexSpace n)) (a : PreparedFittedSolvedAnswer law X V' g' kept near)
      (W : PacketRequest m n k b), IsOpen near ∧ Blueprint.complexify b ∈ near ∧ a.part = univ ∧
        (∀ e, a.working.member e = W) ∧ PaysFiniteRequest R W ∧ W.retainedJoins = R.retainedJoins ∧
        a.working.controls.backstep = R.backstep ∧ R.backstep + marginOf a < (law.working a.old).controls.backstep := by
  obtain ⟨ceiling, positive, word⟩ := exists_selectedNativeFittedInitialClassWithMargin law X V' g' kept short marginOf build R
  obtain ⟨wordCap, word0, room, openedRoom, germRoom, bound, W₀, select⟩ := word R (PacketRequest.SameItems.refl R)
  let cap (j : Fin m) := min (ceiling j) (wordCap j)
  have cap0 (j : Fin m) : 0 < cap j := lt_min (positive j) (word0 j)
  let request := R.lowerAngles cap cap0
  obtain ⟨a, W, on, members, later, joins, fit, jet, taylor, cls, clock, time, _⟩ :=
    select request (R.sameBeforeCeiling_lowerAngles cap cap0) fun j _ => R.lowerAngles_below cap cap0 j
  -- The answer's fitted near is one of the prepared class rooms.
  refine ⟨a.1.1, a.2, W, a.1.2.1, a.1.2.2, Set.Subset.antisymm (subset_univ _) on, members,
    (R.pays_lowerAngles cap cap0).trans (pays_of_later later), joins, clock, time⟩

/-- One fixed finite request selects its actual reserved answer of the
whole solved list. The request keeps its joins and is paid at the
angles of its finite prepared calculation.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77`.
-/
theorem exists_selectedNativeFittedInitial [NeZero v] (short : law.ShortWindows)
    (build : NativeFittedCentralInitialConstruction law X V' g' kept)
    (R : PacketRequest m n k b) :
    ∃ (near : Set (ComplexSpace n)) (a : PreparedFittedSolvedAnswer law X V' g' kept near)
      (W : PacketRequest m n k b), IsOpen near ∧ Blueprint.complexify b ∈ near ∧ a.part = univ ∧
        (∀ e, a.working.member e = W) ∧ PaysFiniteRequest R W ∧ W.retainedJoins = R.retainedJoins ∧
        a.working.controls.backstep = R.backstep ∧ R.backstep + a.reserve < (law.working a.old).controls.backstep :=
  exists_selectedNativeFittedInitialWithMargin law X V' g' kept short (fun a => a.reserve) build R

#print axioms exists_selectedNativeFittedInitialClassWithMargin
#print axioms exists_selectedNativeFittedInitialClass
#print axioms selectedNativeFittedInitial_joinlessWithMargin
#print axioms selectedNativeFittedInitial_joinless
#print axioms exists_selectedNativeFittedInitialWithMargin
#print axioms exists_selectedNativeFittedInitial

end Hilbert16.CleanRoom.Series
