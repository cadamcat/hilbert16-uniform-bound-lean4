import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ColumnLaw
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedEstimatesReserved
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The selected solved answer at its fitted controls

The old demand is fixed before choosing the old answer. The chosen
answer supplies a room and numerical controls, then the new answer
uses the canonical cuts and the admitted families at that request.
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
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b} (atoms : (Fin v → ItemDomainLists m n b) → Fin v → FrameAtom C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q)

/-- The selected old answer, fitted cuts, ordinary room, and actual
pulled sweeps of a new finite answer. Its reserve belongs to the answer.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:34–77,101–127,223–241`.
-/
structure SolvedReservedAnswer (g' : Fin v → PacketRequest m n k b → ℝ)
    (lists : Fin v → ItemDomainLists m n b) (near : Set (ComplexSpace n)) (kept : KeptItems m v) where
  old : A₀.Answer
  on : A₀.On old univ
  working : ListRequest m n k v b
  part : Set (Fin v)
  closed : ∀ e ∈ part, ClosedItems (atoms lists e).core (working.items e)
  ordinary : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ working.controls.ordinary.larger → t ∈ (atoms lists e).core.ordinaryDomain
  fits : ∀ e ∈ part, OrdinaryRoomFits (atoms lists e).core (PacketRequest.empty working.controls.ordinary)
    { working.member e with ordinaryDomainRequirements := [] }
  roomIn : ∀ e ∈ part, RoomInRequirements (working.member e)
  side : ℝ
  jets : ℕ
  follows : FollowsControls G near (A₀.working old).controls side jets working.controls
  joins : (A₀.working old).controls.retainedJoins = working.controls.retainedJoins
  asked : ∀ x I, kept.Asked working.items part x I → I.In ((A₀.working old).items x)
  reserve : ℝ
  nonnegative : 0 ≤ reserve
  sweeps : CurveSweeps V'.chart (A₀.good old).index
  sweepRoom : near ⊆ sweeps.near
  sweepOrder : sweeps.order ≤ jets
  reply : ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (sub : range index ⊆ part) (ι : Type)
    (A : ControlledPacketTests F b working.controls ι), A.InAngularRooms → V'.carrier.Carries A →
    SheetPreparedAdmission A reserve →
    ∀ seed : ∀ e i, PacketFlagEvaluation (atoms lists (index e)).core ((A.withItems (working.items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReplyWithin (working.select index) A (fun e => atoms lists (index e))
        (fun e => (closed (index e) (sub (mem_range_self e))).cuts working.controls) seed (fun e => g' (index e))
        (fun _ => (⟨(A₀.good old).index, (A₀.good old).finite, sweeps⟩ : GoodSweeps V'.chart).sets δ)
        (working.controls.safeIntervalLength / 3)

/-- The selected reserve and sweeps have the exact room, order and
literal short-window reply of the fitted finite answer. -/
theorem exists_solvedReservedAnswer {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimatesReserved A₀ atoms V' branch g' (fun c => c.safeIntervalLength / 3) kept False)
    (lists : Fin v → ItemDomainLists m n b)
    (background : ∀ (e : Fin v) (c Wi : PacketRequest m n k b),
      OrdinaryRoomFits (atoms lists e).core (PacketRequest.empty c.ordinary)
        { c.withItems Wi with ordinaryDomainRequirements := [] } →
      BackgroundRoomFits (atoms lists e).core (PacketRequest.empty c.ordinary) (c.withItems Wi))
    (items : Fin v → PacketRequest m n k b) (part : Set (Fin v)) :
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ), (∀ x, kept.Holds items part x (need x)) ∧
      ∀ (B : ℕ) (a₀ : A₀.Answer), A₀.On a₀ univ → Contains (A₀.working a₀) need univ level powers →
        (A₀.working a₀).controls.jetOrder ≤ B → (A₀.working a₀).controls.taylorOrder ≤ B →
        ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (side reserve : ℝ) (settled : PacketRequest m n k b → Prop),
          IsOpen near ∧ Blueprint.complexify b ∈ near ∧
          ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a₀).controls side jets c → settled c →
          ∀ (closed : ∀ e ∈ part, ClosedItems (atoms lists e).core (items e))
            (_ : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger → t ∈ (atoms lists e).core.ordinaryDomain)
            (_ : ∀ e ∈ part, OrdinaryRoomFits (atoms lists e).core (PacketRequest.empty c.ordinary)
              { c.withItems (items e) with ordinaryDomainRequirements := [] })
            (_ : ∀ e ∈ part, RoomInRequirements (c.withItems (items e))) (_ : A₀.On a₀ univ)
            (_ : (A₀.working a₀).controls.retainedJoins = c.retainedJoins)
            (_ : ∀ x I, kept.Asked items part x I → I.In ((A₀.working a₀).items x)),
          ∃ a : SolvedReservedAnswer A₀ atoms V' g' lists near kept,
            a.old = a₀ ∧ a.working = ⟨c, items⟩ ∧ a.part = part ∧ a.reserve = reserve := by
  obtain ⟨need, level, powers, holds, pay⟩ := estimates.pay items part
  refine ⟨need, level, powers, holds, fun B a₀ on contains orderJ orderT => ?_⟩
  obtain ⟨near, jets, side, reserve, settled, sweeps, reserve0, sweepRoom, sweepOrder, value, owner, offset, period, opened, germ, reply⟩ :=
    pay B a₀ on contains orderJ orderT
  refine ⟨near, jets, side, reserve, settled, opened, germ, fun c follows paid closed ordinary fits roomIn onU joins asked => ⟨
    { old := a₀
      on := onU
      working := ⟨c, items⟩
      part := part
      closed := closed
      ordinary := ordinary
      fits := fits
      roomIn := roomIn
      side := side
      jets := jets
      follows := follows
      joins := joins
      asked := asked
      reserve := reserve
      nonnegative := reserve0
      sweeps := sweeps
      sweepRoom := sweepRoom
      sweepOrder := sweepOrder
      reply := ?_ }, rfl, rfl, rfl, rfl⟩⟩
  intro w index sub ι A rooms carries admitted seed lifts δ hδ
  have within := reply c follows paid lists index sub
    (fun e => closed (index e) (sub (mem_range_self e))) (fun e => ordinary (index e) (sub (mem_range_self e)))
    (fun e => fits (index e) (sub (mem_range_self e)))
    (fun e => background (index e) c (items (index e)) (fits (index e) (sub (mem_range_self e)))) ι A rooms carries admitted
    seed lifts (fun h => h.elim) δ hδ
  obtain ⟨J, read, cutoff, cuts, back, grows, far, numerical, ready, columns⟩ := within
  refine ⟨J, read, cutoff, cuts, back, grows, far, numerical, ready, fun e i u past target win => ?_⟩
  have good (mark : Bool → Fin m → G.Lift) (o : Option (Fin m)) :=
    solvedSweeps_sets A₀ V' branch value owner offset period δ mark o
  exact columns e i u past target (win.mono (fun o => (good _ o).subset))

/-- The selected short window is read on the literal restriction of
the family supplied at the reserve of the exact answer. -/
theorem SolvedReservedAnswer.replyAtEarlier
    {g' : Fin v → PacketRequest m n k b → ℝ} {lists : Fin v → ItemDomainLists m n b} {near : Set (ComplexSpace n)}
    {kept : KeptItems m v} {a : SolvedReservedAnswer A₀ atoms V' g' lists near kept} {w : ℕ}
    (index : Fin (w + 1) → Fin v) (sub : range index ⊆ a.part) (ι : Type)
    (fit : a.working.controls.Refines (a.working.controls.withBackstep (a.working.controls.backstep + a.reserve)
      (le_add_of_nonneg_right a.nonnegative)))
    (reference : ControlledPacketTests F b (a.working.controls.withBackstep (a.working.controls.backstep + a.reserve)
      (le_add_of_nonneg_right a.nonnegative)) ι) (rooms : reference.InAngularRooms) (carried : V'.carrier.Carries reference) :
    let A := reference.weaken fit rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (atoms lists (index e)).core ((A.withItems (a.working.items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReplyWithin (a.working.select index) A (fun e => atoms lists (index e))
        (fun e => (a.closed (index e) (sub (mem_range_self e))).cuts a.working.controls) seed (fun e => g' (index e))
        (fun _ => (⟨(A₀.good a.old).index, (A₀.good a.old).finite, a.sweeps⟩ : GoodSweeps V'.chart).sets δ)
        (a.working.controls.safeIntervalLength / 3) := by
  intro A seed lifts δ positive
  have inside : A.InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) rooms
  have carried' : V'.carrier.Carries A := CarriedFamily.weaken carried fit (fun _ => rfl)
  exact a.reply index sub ι A inside carried' (SheetPreparedAdmission.of_weaken a.nonnegative fit rooms carried.tuned) seed lifts δ positive

/-- The exact sweeps of the answer cover its ordinary room at its
working orders. -/
theorem SolvedReservedAnswer.sweeps_fit
    {g' : Fin v → PacketRequest m n k b → ℝ} {lists : Fin v → ItemDomainLists m n b} {near : Set (ComplexSpace n)}
    {kept : KeptItems m v} (a : SolvedReservedAnswer A₀ atoms V' g' lists near kept) :
    closure a.working.controls.ordinary.larger ⊆ a.sweeps.near ∧
      a.sweeps.order ≤ a.working.controls.jetOrder ∧ a.sweeps.order ≤ a.working.controls.taylorOrder :=
  ⟨a.follows.close.trans a.sweepRoom, a.sweepOrder.trans a.follows.jets_le, a.sweepOrder.trans a.follows.taylor_le⟩

#print axioms SolvedReservedAnswer.replyAtEarlier
#print axioms SolvedReservedAnswer.sweeps_fit
#print axioms exists_solvedReservedAnswer

end Hilbert16.CleanRoom.Series
