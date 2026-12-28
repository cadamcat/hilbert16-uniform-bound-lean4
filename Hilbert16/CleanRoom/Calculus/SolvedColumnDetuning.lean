import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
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
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common detuning at a solved safe column

A safe time of the old answer and a good column of the requested
reply both give a safe graph input at the smaller of their two
detunings. The value used here is that of the real graph at the
column, including its free coordinates.
Source: `03-separation.tex:149–172`;
`04-calculus.tex:101–127,1077–1086`.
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
  (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer}
  {branch : Space (n + k) → Space q} {δ δ₀ : ℝ}

/-- The simultaneous good set of an old answer only grows on
decreasing its detuning. -/
theorem good_column_mono_detuning (le : δ ≤ δ₀) :
    (A₀.good a).sets δ₀ none ⊆ (A₀.good a).sets δ none := by
  intro x hx c hc z
  exact (mul_le_mul_of_nonneg_left le (by norm_num)).trans (hx c hc z)

/-- Real times eligible for the cofinal column selection of a solved answer. -/
def oldSafeTimes (branch : Space (n + k) → Space q) (δ : ℝ) (a : A₀.Answer)
    (c : PacketRequest m n k b) {ι : Type} (A : ControlledPacketTests F b c ι) (i : ι) : Set ℝ :=
  {t | (A.test i).geometry.commonStart < t ∧
    realOrdinaryGraphInput (packetRealSourcePath (A.test i) t) (branch (packetRealSourcePath (A.test i) t)) ∈
      (A₀.good a).sets δ none}

variable {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι}
  {i : ι} {t : ℝ} {lift : Bool → Fin m → G.Lift}

/-- The chosen safe time or a good window of the filled reply pays
the graph input of the old column at one positive detuning. -/
theorem detuned_graph_column (δ0 : 0 < δ) (δ₀0 : 0 < δ₀)
    (good : realOrdinaryGraphInput (packetRealSourcePath (A.test i) t) (branch (packetRealSourcePath (A.test i) t)) ∈
          (A₀.good a).sets δ₀ none ∨
      GoodWindows (A.test i) c.collarWindowConstant (Icc (t - c.safeIntervalLength) (t + c.safeIntervalLength))
        (packetRealSourcePath (A.test i)) (solvedGood A₀ branch a δ lift) t) :
    0 < min δ δ₀ ∧ realOrdinaryGraphInput (packetRealSourcePath (A.test i) t) (branch (packetRealSourcePath (A.test i) t)) ∈
      (A₀.good a).sets (min δ δ₀) none := by
  refine ⟨lt_min δ0 δ₀0, ?_⟩
  rcases good with safe | windows
  · exact good_column_mono_detuning A₀ (min_le_right _ _) safe
  · exact good_column_mono_detuning A₀ (min_le_left _ _) windows.column

/-- Both kinds of solved safe times lie after the cut and use the
same positive detuning of the old answer. -/
theorem oldSafeTimes_of_column (δ0 : 0 < δ) (δ₀0 : 0 < δ₀) {H : RateThreshold m}
    (good : t ∈ oldSafeTimes A₀ branch δ₀ a c A i ∨
      (A.test i).geometry.commonStart < t ∧ ForwardTarget A H i t ∧
        GoodWindows (A.test i) c.collarWindowConstant (Icc (t - c.safeIntervalLength) (t + c.safeIntervalLength))
          (packetRealSourcePath (A.test i)) (solvedGood A₀ branch a δ lift) t) :
    t ∈ oldSafeTimes A₀ branch (min δ δ₀) a c A i := by
  rcases good with safe | ⟨after, _, window⟩
  · exact ⟨safe.1, good_column_mono_detuning A₀ (min_le_right _ _) safe.2⟩
  · exact ⟨after, (detuned_graph_column A₀ δ0 δ₀0 (Or.inr window)).2⟩

#print axioms detuned_graph_column
#print axioms oldSafeTimes_of_column

end Hilbert16.CleanRoom.Series
