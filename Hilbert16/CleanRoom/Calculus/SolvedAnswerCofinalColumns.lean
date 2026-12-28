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
import Hilbert16.CleanRoom.Calculus.SolvedCofinalColumns
import Hilbert16.CleanRoom.Calculus.SolvedColumnDetuning
import Hilbert16.CleanRoom.Calculus.SolvedReferenceColumns
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.SafeColumns.Columns
/-! # Cofinal columns of the selected solved answer

The swept columns belong to the actual solved chart, including a
restricted chart. Their neighbourhood and required order are the
ones of the selected answer's sweeps.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:101–127,1077–1087`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {C' : PacketCore G.Lift F n b} {V' : ServedChart C'} {branch : Space (n + k) → Space q}

/-- The good column times for a solved chart use the old graph
inputs and the detuning of their selected sweeps. -/
def graphSafeColumnTimes (oldGood : GoodSweeps V.chart) (branch : Space (n + k) → Space q)
    (detuning : ℝ) {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (i : ι) : Set ℝ :=
  {u | (A.test i).geometry.commonStart < u ∧
    realOrdinaryGraphInput (packetRealSourcePath (A.test i) u) (branch (packetRealSourcePath (A.test i) u)) ∈
      oldGood.sets detuning none}

/-- Cofinal solved columns from pulled sweeps of one selected old
answer. The chart and the pulled lattices determine the same detuning.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,1077–1087`. -/
theorem cofinal_graph_columns_of_sweeps
    (oldGood : GoodSweeps V.chart) (oldLength : ℝ) (oldLength0 : 0 < oldLength)
    (sweeps : CurveSweeps V'.chart oldGood.index)
    (value : ∀ c y, sweeps.value c y = oldGood.sweeps.value c (realOrdinaryGraphInput y (branch y)))
    (offset : sweeps.offset = oldGood.sweeps.offset)
    (period : sweeps.period = oldGood.sweeps.period)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (carried : V'.carrier.Carries A) (room : closure R.ordinary.larger ⊆ sweeps.near)
    (jet : sweeps.order ≤ R.jetOrder) (taylor : sweeps.order ≤ R.taylorOrder)
    (length : 3 * oldLength ≤ R.safeIntervalLength) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (t : ℝ), (A.test i).geometry.commonStart < t →
      (∀ u ∈ Icc t (t + R.safeIntervalLength), H.Ready (A.test i).path u) →
      ∃ u ∈ Icc t (t + R.safeIntervalLength), u ∈ graphSafeColumnTimes oldGood branch (letI := oldGood.finite; oldGood.sweeps.columnDetuning) A i := by
  letI := oldGood.finite
  have detuning : oldGood.sweeps.columnDetuning = sweeps.columnDetuning := by
    change oldGood.sweeps.columnDetuning = sweeps.columnDetuning
    simp only [CurveSweeps.columnDetuning, period]
  obtain ⟨H, common, meet⟩ :=
    sweeps.reference_columns_atDetuning (δ := oldGood.sweeps.columnDetuning) detuning.le jet taylor
      (fun i => (carried.tuned i).tuned) carried.references room
      oldLength oldLength0 length
  refine ⟨H, common, fun i t past ready => ?_⟩
  obtain ⟨u, whereU, good⟩ := meet i t past ready
  have lower : t ≤ u := by linarith [whereU.1, oldLength0]
  have upper : u ≤ t + R.safeIntervalLength := by linarith [whereU.2]
  refine ⟨u, ⟨lower, upper⟩, past.trans_le lower, ?_⟩
  intro c _ q
  have safe := good c trivial q
  rw [value, offset, period] at safe
  exact safe


/-- Cofinal safe columns for the exact sweeps of the selected answer.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,1077–1087`.
-/
theorem SolvedColumns.cofinal_of_sweeps
    (law : ListAnswers (V.restrict cut) old g) (a : law.Answer)
    (sweeps : CurveSweeps V'.chart (law.good a).index)
    (value : ∀ c y, sweeps.value c y = (law.good a).sweeps.value c (realOrdinaryGraphInput y (branch y)))
    (offset : sweeps.offset = (law.good a).sweeps.offset)
    (period : sweeps.period = (law.good a).sweeps.period)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (carried : V'.carrier.Carries A) (room : closure R.ordinary.larger ⊆ sweeps.near)
    (jet : sweeps.order ≤ R.jetOrder) (taylor : sweeps.order ≤ R.taylorOrder)
    (length : 3 * (law.working a).controls.safeIntervalLength ≤ R.safeIntervalLength) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (t : ℝ), (A.test i).geometry.commonStart < t →
      (∀ u ∈ Icc t (t + R.safeIntervalLength), H.Ready (A.test i).path u) →
      ∃ u ∈ Icc t (t + R.safeIntervalLength), u ∈ oldSafeTimes law branch (solvedColumnDetuning law a) a R A i := by
  letI := (law.good a).finite
  have detuning : solvedColumnDetuning law a = sweeps.columnDetuning := by
    change (law.good a).sweeps.columnDetuning = sweeps.columnDetuning
    simp only [CurveSweeps.columnDetuning, period]
  obtain ⟨H, common, meet⟩ :=
    sweeps.reference_columns_atDetuning (δ := solvedColumnDetuning law a) detuning.le jet taylor
      (fun i => (carried.tuned i).tuned) carried.references room
      (law.working a).controls.safeIntervalLength (law.working a).controls.safeIntervalLength_positive length
  refine ⟨H, common, fun i t past ready => ?_⟩
  obtain ⟨u, whereU, good⟩ := meet i t past ready
  have lower : t ≤ u := by linarith [whereU.1, (law.working a).controls.safeIntervalLength_positive]
  have upper : u ≤ t + R.safeIntervalLength := by linarith [whereU.2]
  refine ⟨u, ⟨lower, upper⟩, past.trans_le lower, ?_⟩
  intro c _ q
  have safe := good c trivial q
  rw [value, offset, period] at safe
  exact safe

/-- At the selected answer, the cofinal column reader uses the solved
sweeps of its chart, with the original detuning and safe interval. -/
theorem SolvedColumns.exists_cofinal_atAnswer
    (law : ListAnswers (V.restrict cut) old g) (a : law.Answer)
    (columns : SolvedColumns law V' branch) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        V'.carrier.Carries A → closure R.ordinary.larger ⊆ near → jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
        3 * (law.working a).controls.safeIntervalLength ≤ R.safeIntervalLength →
        ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (t : ℝ), (A.test i).geometry.commonStart < t →
          (∀ u ∈ Icc t (t + R.safeIntervalLength), H.Ready (A.test i).path u) →
          ∃ u ∈ Icc t (t + R.safeIntervalLength), u ∈ oldSafeTimes law branch (solvedColumnDetuning law a) a R A i := by
  obtain ⟨sweeps, value, _, offset, period⟩ := columns a
  refine ⟨sweeps.near, sweeps.order, sweeps.near_open, sweeps.near_mem, ?_⟩
  intro R ι A carried room jet taylor length
  exact cofinal_of_sweeps law a sweeps value offset period A carried room jet taylor length

#print axioms cofinal_graph_columns_of_sweeps
#print axioms SolvedColumns.cofinal_of_sweeps
#print axioms SolvedColumns.exists_cofinal_atAnswer

end Hilbert16.CleanRoom.Series
