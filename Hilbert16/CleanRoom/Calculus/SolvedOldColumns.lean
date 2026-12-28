import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedColumnDetuning
import Hilbert16.CleanRoom.Calculus.SolvedReferenceColumns
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common old safe times of a solved reply

The detuning is chosen with the old answer. The safe times are its
detuned real inputs pulled back along the branch, and meet every ready
interval of the solved request in the inherited sweep room.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:101–127,1077–1087`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (A₀ : ListAnswers (V.restrict frameCut) old g) {K : PacketCore G.Lift F n b} {V' : ServedChart K}
  {branch : Space (n + k) → Space q}

/-- At the inherited sweep order and room, one positive detuning of each
old answer gives common safe times on every carried family. -/
theorem exists_solved_oldSafe (columns : SolvedColumns A₀ V' branch) :
    ∃ (sweepOrder : A₀.Answer → ℕ) (sweepRoom : A₀.Answer → Set (ComplexSpace n)) (δ : A₀.Answer → ℝ),
      (∀ a, IsOpen (sweepRoom a) ∧ Blueprint.complexify b ∈ sweepRoom a ∧ 0 < δ a) ∧
      ∀ a (c : PacketRequest m n k b) {ι : Type} (A : ControlledPacketTests F b c ι),
        V'.carrier.Carries A → sweepOrder a ≤ c.jetOrder → sweepOrder a ≤ c.taylorOrder →
        closure c.ordinary.larger ⊆ sweepRoom a → 3 * (A₀.working a).controls.safeIntervalLength ≤ c.safeIntervalLength →
        ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (t : ℝ), (A.test i).geometry.commonStart < t →
          (∀ u ∈ Icc t (t + c.safeIntervalLength), H.Ready (A.test i).path u) →
          ∃ u ∈ Icc t (t + c.safeIntervalLength), u ∈ oldSafeTimes A₀ branch (δ a) a c A i := by
  classical
  choose S value owner offset period using columns
  have detuned (a : A₀.Answer) :=
    letI := (A₀.good a).finite
    (S a).exists_reference_columns
  choose δ positive pay using detuned
  refine ⟨fun a => (S a).order, fun a => (S a).near, δ,
    fun a => ⟨(S a).near_open, (S a).near_mem, positive a⟩, fun a c ι A carried jet taylor fit length => ?_⟩
  let len := (A₀.working a).controls.safeIntervalLength
  obtain ⟨H, common, meet⟩ := pay a (A := A) (δ := δ a) le_rfl jet taylor
    (fun i => (carried.tuned i).tuned) carried.references fit len (A₀.working a).controls.safeIntervalLength_positive length
  refine ⟨H, common, fun i t past ready => ?_⟩
  obtain ⟨u, whereU, good⟩ := meet i t past ready
  have lenPos : 0 < len := (A₀.working a).controls.safeIntervalLength_positive
  have lower : t ≤ u := by linarith [whereU.1]
  have upper : u ≤ t + c.safeIntervalLength := by
    change 3 * len ≤ c.safeIntervalLength at length
    linarith [whereU.2]
  refine ⟨u, ⟨lower, upper⟩, past.trans_le lower, ?_⟩
  let Q : GoodSweeps V'.chart := ⟨(A₀.good a).index, (A₀.good a).finite, S a⟩
  change packetRealSourcePath (A.test i) u ∈ Q.sets (δ a) none at good
  have same := solvedSweeps_sets (A₀ := A₀) (G := G) (V' := V') (branch := branch) (value a) (owner a) (offset a) (period a)
      (δ a) (fun sign j => V'.mark (A.test i).path.freeLog sign j) none
  rw [same] at good
  exact good

#print axioms exists_solved_oldSafe

end Hilbert16.CleanRoom.Series
