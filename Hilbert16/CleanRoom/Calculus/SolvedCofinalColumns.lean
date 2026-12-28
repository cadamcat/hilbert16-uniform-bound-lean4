import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedColumnCurves
import Hilbert16.CleanRoom.Calculus.SolvedColumnDetuning
import Hilbert16.CleanRoom.Calculus.SolvedOldColumns
import Hilbert16.CleanRoom.Calculus.SolvedReferenceColumns
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.SafeColumns.Columns
/-! # Cofinal safe columns in the planned ordinary room of a solved reply

The old working class provides a common ordinary room and a bound of
its orders. These determine the order and room of the cofinal column
read. The detuning belongs to the old answer's sweep periods.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:101–127,1077–1087`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

abbrev solvedColumnDetuning (law : ListAnswers (V.restrict cut) old g) (a : law.Answer) : ℝ :=
  letI := (law.good a).finite
  (law.good a).sweeps.columnDetuning

theorem solvedColumnDetuning_pos (law : ListAnswers (V.restrict cut) old g) (a : law.Answer) :
    0 < solvedColumnDetuning law a :=
  letI := (law.good a).finite
  (law.good a).sweeps.columnDetuning_positive

/-- The selected old room and order bound suffice to pay one room and
one order for the old sweeps meeting that room and order. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_cofinal_columns_atRoom
    (G : SheetGraph X L weight) (one : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    (law : ListAnswers (V.restrict cut) old g)
    {near₀ : Set (ComplexSpace (n + q))} (opened₀ : IsOpen near₀)
    (germ₀ : Blueprint.complexify (Fin.append b u) ∈ near₀) (bound : ℕ)
    {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C') (chart : V'.chart = G.wideChartCore)
    {branch : Space (n + k) → Space q} (agree : ∀ y ∈ G.wideChartCore.realDomain, branch y = G.wide.value y) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ a : law.Answer, near₀ ⊆ (law.good a).sweeps.near → (law.good a).sweeps.order ≤ bound →
        ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
          V'.carrier.Carries A → closure R.ordinary.larger ⊆ near → jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
          3 * (law.working a).controls.safeIntervalLength ≤ R.safeIntervalLength →
          ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (t : ℝ), (A.test i).geometry.commonStart < t →
            (∀ u ∈ Icc t (t + R.safeIntervalLength), H.Ready (A.test i).path u) →
            ∃ u ∈ Icc t (t + R.safeIntervalLength), u ∈ oldSafeTimes law branch (solvedColumnDetuning law a) a R A i := by
  obtain ⟨near, jets, opened, germ, covering⟩ := G.wideChartCore_sweeps_in one anchors opened₀ germ₀ bound agree
  refine ⟨near, jets, opened, germ, fun a sub order R ι A carried room jet taylor length => ?_⟩
  letI := (law.good a).finite
  let S₀ := (law.good a).sweeps
  have oldRoom : near₀ ⊆ S₀.near := sub
  have oldOrder : S₀.order ≤ bound := order
  obtain ⟨T, nearEq, jetEq, value, _, offset, period⟩ := covering S₀ oldRoom oldOrder
  have equalDetuning : solvedColumnDetuning law a = T.columnDetuning := by
    change S₀.columnDetuning = T.columnDetuning
    simp only [CurveSweeps.columnDetuning, period]
  have read : FrameReferences G.wideChartCore A := chart ▸ carried.references
  obtain ⟨H, common, meet⟩ := T.reference_columns_atDetuning (δ := solvedColumnDetuning law a) equalDetuning.le
    (jetEq ▸ jet) (jetEq ▸ taylor) (fun i => (carried.tuned i).tuned) read (nearEq ▸ room)
    (law.working a).controls.safeIntervalLength (law.working a).controls.safeIntervalLength_positive length
  refine ⟨H, common, fun i t past ready => ?_⟩
  obtain ⟨u, whereU, good⟩ := meet i t past ready
  have positive := (law.working a).controls.safeIntervalLength_positive
  have lower : t ≤ u := by linarith [whereU.1]
  have upper : u ≤ t + R.safeIntervalLength := by linarith [whereU.2]
  refine ⟨u, ⟨lower, upper⟩, past.trans_le lower, ?_⟩
  intro c _ q
  have test := good c trivial q
  rw [value, offset, period] at test
  exact test

/-- The selected old room and order bound suffice to pay one room and
one order for all cofinal column reads of that class of old answers. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_cofinal_columns_in
    (G : SheetGraph X L weight) (one : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    (law : ListAnswers (V.restrict cut) old g)
    (fits : ∀ a, (law.working a).controls.ordinary.larger ⊆ (law.good a).sweeps.near)
    (orders : ∀ a, (law.good a).sweeps.order ≤ (law.working a).controls.jetOrder)
    {near₀ : Set (ComplexSpace (n + q))} (opened₀ : IsOpen near₀)
    (germ₀ : Blueprint.complexify (Fin.append b u) ∈ near₀) (bound : ℕ)
    {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C') (chart : V'.chart = G.wideChartCore)
    {branch : Space (n + k) → Space q} (agree : ∀ y ∈ G.wideChartCore.realDomain, branch y = G.wide.value y) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ a : law.Answer, near₀ ⊆ (law.working a).controls.ordinary.larger → (law.working a).controls.jetOrder ≤ bound →
        ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
          V'.carrier.Carries A → closure R.ordinary.larger ⊆ near → jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
          3 * (law.working a).controls.safeIntervalLength ≤ R.safeIntervalLength →
          ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (t : ℝ), (A.test i).geometry.commonStart < t →
            (∀ u ∈ Icc t (t + R.safeIntervalLength), H.Ready (A.test i).path u) →
            ∃ u ∈ Icc t (t + R.safeIntervalLength), u ∈ oldSafeTimes law branch (solvedColumnDetuning law a) a R A i := by
  obtain ⟨near, jets, opened, germ, reads⟩ :=
    G.exists_cofinal_columns_atRoom one anchors law opened₀ germ₀ bound V' chart agree
  exact ⟨near, jets, opened, germ, fun a sub order => reads a (sub.trans (fits a)) ((orders a).trans order)⟩

/-- Once an old answer is selected, its own sweep room and order
fix the cofinal column reader before any family is sampled. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_cofinal_columns_atAnswer
    (G : SheetGraph X L weight) (one : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    (law : ListAnswers (V.restrict cut) old g) (a : law.Answer)
    {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C') (chart : V'.chart = G.wideChartCore)
    {branch : Space (n + k) → Space q} (agree : ∀ y ∈ G.wideChartCore.realDomain, branch y = G.wide.value y) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        V'.carrier.Carries A → closure R.ordinary.larger ⊆ near → jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
        3 * (law.working a).controls.safeIntervalLength ≤ R.safeIntervalLength →
        ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (t : ℝ), (A.test i).geometry.commonStart < t →
          (∀ u ∈ Icc t (t + R.safeIntervalLength), H.Ready (A.test i).path u) →
          ∃ u ∈ Icc t (t + R.safeIntervalLength), u ∈ oldSafeTimes law branch (solvedColumnDetuning law a) a R A i := by
  obtain ⟨near, jets, opened, germ, read⟩ :=
    G.exists_cofinal_columns_atRoom one anchors law (law.good a).sweeps.near_open
      (law.good a).sweeps.near_mem (law.good a).sweeps.order V' chart agree
  exact ⟨near, jets, opened, germ, read a subset_rfl le_rfl⟩

#print axioms solvedColumnDetuning_pos
#print axioms SheetGraph.exists_cofinal_columns_atRoom
#print axioms SheetGraph.exists_cofinal_columns_in
#print axioms SheetGraph.exists_cofinal_columns_atAnswer

end Hilbert16.CleanRoom.Series
