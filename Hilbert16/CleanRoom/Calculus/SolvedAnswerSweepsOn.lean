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
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.SolvedAnswerOn
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.WindowComparisonAdmission
import Hilbert16.CleanRoom.Calculus.WindowPreparedAdmission
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The swept reply of a solved answer

The chosen old sweeps give the new good inputs through the same
real branch. The packet bounds keep the canonical cuts and seeds
of the admitted reading family.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:101–127,223–241,943–1105`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} {A₀ : ListAnswers (V.restrict frameCut) old g}
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {V' : ServedChart C'}
  {branch : Space (n + k) → Space q} {g' : Fin v → PacketRequest m n k b → ℝ}
  {lists : Fin v → ItemDomainLists m n b} {near : Set (ComplexSpace n)} {kept : KeptItems m v}
  {Admitted : A₀.Answer → {c : PacketRequest m n k b} → {ι : Type} → ControlledPacketTests F b c ι → Prop}

/-- Use the old answer's sweep family on the real branch. -/
def SolvedAnswerOn.goodSweeps (a : SolvedAnswerOn A₀ X V' branch g' lists near kept Admitted)
    (columns : SolvedColumns A₀ V' branch) : GoodSweeps V'.chart :=
  ⟨(A₀.good a.old).index, (A₀.good a.old).finite, (columns a.old).choose⟩

/-- The selected solved reply reads the good inputs of its actual
solved sweeps, at any positive detuning. -/
theorem SolvedAnswerOn.replyAtSweeps (a : SolvedAnswerOn A₀ X V' branch g' lists near kept Admitted)
    (columns : SolvedColumns A₀ V' branch) {w : ℕ}
    (index : Fin (w + 1) → Fin v) (sub : range index ⊆ a.part) (ι : Type)
    (A : ControlledPacketTests F b a.working.controls ι) (angular : A.InAngularRooms)
    (carried : V'.carrier.Carries A) (admitted : Admitted a.old A)
    (seed : ∀ e i, PacketFlagEvaluation (X.atom lists (index e)).core ((A.withItems (a.working.items (index e))).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) {δ : ℝ} (positive : 0 < δ) :
    ListReply (a.working.select index) A (fun e => X.atom lists (index e))
      (fun e => (a.closed (index e) (sub (mem_range_self e))).cuts a.working.controls)
      seed (fun e => g' (index e)) (fun _ => (a.goodSweeps columns).sets δ) := by
  refine (a.reply index sub ι A angular carried admitted seed lifts δ positive).anti fun l o => ?_
  obtain ⟨value, owner, offset, period⟩ := (columns a.old).choose_spec
  exact (solvedSweeps_sets A₀ V' branch value owner offset period δ l o).subset

/-- At the reserved request, the actual earlier family supplies
the reply on its literal reading, including every compatible seed. -/
theorem SolvedAnswerOn.replyAtReservedSweeps {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (a : SolvedAnswerOn A₀ X V' branch g' lists near kept (fun _ {_ _} A => WindowPreparedAdmission B A reserve))
    (columns : SolvedColumns A₀ V' branch) {w : ℕ}
    (index : Fin (w + 1) → Fin v) (sub : range index ⊆ a.part) (ι : Type)
    (fit : a.working.controls.Refines
      (a.working.controls.withBackstep (a.working.controls.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (reference : ControlledPacketTests F b
      (a.working.controls.withBackstep (a.working.controls.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι)
    (held : WindowAdmittedFamily B reference) (carried : V'.carrier.Carries reference) :
    let A := reference.weaken fit rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (X.atom lists (index e)).core ((A.withItems (a.working.items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReply (a.working.select index) A (fun e => X.atom lists (index e))
        (fun e => (a.closed (index e) (sub (mem_range_self e))).cuts a.working.controls)
        seed (fun e => g' (index e)) (fun _ => (a.goodSweeps columns).sets δ) := by
  intro A seed lifts δ positive
  have angular : A.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) held.angular
  have carried' : V'.carrier.Carries A := CarriedFamily.weaken carried fit (fun _ => rfl)
  have prepared : WindowPreparedAdmission B A reserve := WindowPreparedAdmission.of_weaken nonnegative held fit
  exact a.replyAtSweeps columns index sub ι A angular carried' prepared seed lifts positive

/-- At the reserved request, the actual earlier family supplies
the reply on its literal reading, including every compatible seed. -/
theorem SolvedAnswerOn.replyAtEarlierSweeps {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (a : SolvedAnswerOn A₀ X V' branch g' lists near kept (fun _ {_ _} A => SheetPreparedAdmission A reserve))
    (columns : SolvedColumns A₀ V' branch) {w : ℕ}
    (index : Fin (w + 1) → Fin v) (sub : range index ⊆ a.part) (ι : Type)
    (fit : a.working.controls.Refines
      (a.working.controls.withBackstep (a.working.controls.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (reference : ControlledPacketTests F b
      (a.working.controls.withBackstep (a.working.controls.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι)
    (rooms : reference.InAngularRooms) (carried : V'.carrier.Carries reference) :
    let A := reference.weaken fit rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (X.atom lists (index e)).core ((A.withItems (a.working.items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReply (a.working.select index) A (fun e => X.atom lists (index e))
        (fun e => (a.closed (index e) (sub (mem_range_self e))).cuts a.working.controls)
        seed (fun e => g' (index e)) (fun _ => (a.goodSweeps columns).sets δ) := by
  intro A seed lifts δ positive
  have angular : A.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) rooms
  have carried' : V'.carrier.Carries A := CarriedFamily.weaken carried fit (fun _ => rfl)
  have prepared : SheetPreparedAdmission A reserve := SheetPreparedAdmission.of_weaken nonnegative fit rooms carried.tuned
  exact a.replyAtSweeps columns index sub ι A angular carried' prepared seed lifts positive

#print axioms SolvedAnswerOn.replyAtSweeps
#print axioms SolvedAnswerOn.replyAtReservedSweeps
#print axioms SolvedAnswerOn.replyAtEarlierSweeps

end Hilbert16.CleanRoom.Series
