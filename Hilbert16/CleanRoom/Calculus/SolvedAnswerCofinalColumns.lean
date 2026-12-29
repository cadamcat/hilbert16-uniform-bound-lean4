import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedColumnCurves
import Hilbert16.CleanRoom.Calculus.SolvedReferenceColumns
/-! # Cofinal columns of the selected solved answer

The swept columns belong to the actual solved chart, including a
restricted chart. Their neighbourhood and required order are the
ones of the selected answer's sweeps.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:101–127,1077–1087`.
-/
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

end Hilbert16.CleanRoom.Series
