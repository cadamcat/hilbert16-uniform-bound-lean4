import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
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
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.EnteringBranchJets
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # The real Taylor remainder between the two columns

The earlier free path supplies the numerical comparisons between
the target column and the safe column. On this interval the real
branch has one bound for the extra derivative used in the correction.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:46–77,101–127,663–709,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ContDiff

variable {Tag T₀ T₁ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {b₀ : Space n₀} {u : Space q} {C₀ : PacketCore T₀ F n₀ b₀} {C₁ : PacketCore T₁ F n b}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- Read the numerical comparisons at a bounded distance to the
left of a column, using the earlier reference's consecutive floor. -/
theorem PreparedReferenceData.exists_ready_window {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
    (D : PreparedReferenceData A reserve nonnegative) (path : ∀ i, (D.reference.test i).path = (A.test i).path)
    (shape : LeftSlack.BlockShape F) {H : RateThreshold m} (common : CommonFar A H)
    {span : ℝ} (span0 : 0 ≤ span) (enough : span + 3 ≤ reserve) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i v, (A.test i).geometry.commonStart < v → gate.Ready (A.test i).path v →
        ∀ t, v - span ≤ t → H.Ready (A.test i).path t := by
  obtain ⟨gate, commonGate, ready⟩ := controlledFamily_ready_entering_window_of_explicit D.reference shape D.explicitAtCut span0 common
  refine ⟨gate, commonGate, fun i v past readyV t close => ?_⟩
  have early : (D.reference.test i).geometry.commonStart + span + 3 < v := by
    rw [D.cut]
    have cut := (A.test i).geometry_backstep ▸ past
    linarith
  rw [← path i]
  exact ready i v early (by rwa [path i]) t close

/-- The real graph curve is uniformly controlled on the segment
between two close columns, including a target near the short cut. -/
theorem SheetGraph.exists_prepared_column_curve (G : SheetGraph X L weight) (oneRoom : X.square.OneRoomReads)
    (anchors : PacketRegimeWitness C₀) {d : ℕ} (d0 : 0 < d) :
    ∃ U : Set (Space n), IsOpen U ∧ b ∈ U ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {reserve : ℝ} {nonnegative : 0 ≤ reserve},
        4 ≤ reserve → ∀ D : PreparedReferenceData A reserve nonnegative,
        (∀ i, (D.reference.test i).path = (A.test i).path) → LeftSlack.BlockShape F →
        2 ≤ R.jetOrder → d ≤ R.jetOrder → (∀ i, TunedFreeRules (A.test i).path) →
        FrameReferences C₁ A →
        (∀ x : Space n, Blueprint.complexify x ∈ R.ordinary.larger → x ∈ U) →
        ∃ (H : RateThreshold m) (M : ℝ), CommonFar A H ∧ 0 ≤ M ∧
          ∀ i (v a : ℝ), (A.test i).geometry.commonStart < v → (A.test i).geometry.commonStart < a →
            H.Ready (A.test i).path v → |a - v| ≤ 1 → ∀ t ∈ uIcc v a, ∀ j : Fin (n + q),
              ContDiffAt ℝ (d : ℕ) (fun s => compositeOldReference (A.test i) G.wide.value s j) t ∧
              ‖realJet d (fun s => (compositeOldReference (A.test i) G.wide.value s j : ℂ)) t‖ ≤ M := by
  obtain ⟨U, opened, contains, jetsAt⟩ := G.entering_curve_jets oneRoom anchors d d0 (C₁ := C₁)
  refine ⟨U, opened, contains, fun {R ι} A {reserve nonnegative} enough D path shape two jets tuned refs fit => ?_⟩
  obtain ⟨jetGate, M, common, M0, jetRead⟩ := jetsAt A two jets tuned refs
  obtain ⟨H, commonH, ready⟩ := D.exists_ready_window path shape common (span := 1) zero_le_one (by linarith)
  refine ⟨H, M, commonH, M0, fun i v a pastV pastA atV close t segment j => ?_⟩
  have tPast := (lt_min pastV pastA).trans_le segment.1
  have lower : v - 1 ≤ t := le_trans (le_min (by linarith) (by linarith [(abs_le.mp close).1])) segment.1
  have atT := ready i v pastV atV t lower
  have cut : (A.test i).workingAnchor - R.backstep < t :=
    (A.test i).geometry_backstep.symm.trans_lt tPast
  have ray := (A.test i).root_ray_of_cut_lt C₁.firstBand C₁.firstBand_zero true cut
  obtain ⟨domain, range⟩ := (A.test i).room_ordinary_range ray
  rw [(A.test i).ordinary.real_agreement t domain] at range
  exact jetRead i t j tPast atT (fit _ range)

/-- At the nearby safe column, the wide root reads the carried frame. -/
theorem SheetGraph.exists_prepared_wide_column_background (G : SheetGraph X L weight)
    (σ : G.SheetRoom)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι} {U : Set (Space n)}
    (fam : G.RoomFamily σ A) (fit : RoomBox σ R U) {reserve : ℝ} {nonnegative : 0 ≤ reserve} (enough : 4 ≤ reserve)
    (D : PreparedReferenceData A reserve nonnegative) (path : ∀ i, (D.reference.test i).path = (A.test i).path)
    (shape : LeftSlack.BlockShape F) :
    ∃ (H : RateThreshold m), CommonFar A H ∧
      ∀ i (v a : ℝ), (A.test i).geometry.commonStart < v → (A.test i).geometry.commonStart < a →
        H.Ready (A.test i).path v → |a - v| ≤ 1 →
        (A.test i).path.referenceBackground a = W.chart.realBackgroundFunction
          (realOrdinaryGraphInput (packetRealSourcePath (A.test i) a) (G.wide.value (packetRealSourcePath (A.test i) a))) := by
  obtain ⟨H, common, inside⟩ := fam.exists_inside fit
  obtain ⟨H', common', ready⟩ := D.exists_ready_window path shape common (span := 1) zero_le_one (by linarith)
  refine ⟨H', common', fun i v a pastV pastA hit close => ?_⟩
  have cut : (A.test i).workingAnchor - R.backstep < a := (A.test i).geometry_backstep.symm.trans_lt pastA
  have atColumn : H.Ready (A.test i).path a := ready i v pastV hit a (by linarith [(abs_le.mp close).1])
  have ray := (A.test i).root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero true cut
  obtain ⟨rayDom, range⟩ := (A.test i).room_ordinary_range ray
  rw [(A.test i).ordinary.real_agreement a rayDom] at range
  exact fam.references i a cut (inside i a cut.le atColumn range)

/-- At the nearby safe column, the wide root belongs to the
actual real branch room and reads the carried frame there. -/
theorem SheetGraph.exists_prepared_column_branch (G : SheetGraph X L weight)
    (σ : G.SheetRoom) (oldFree : σ.oldFree ⊆ S.context.freeDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι} {U : Set (Space n)}
    (fam : G.RoomFamily σ A) (fit : RoomBox σ R U) {reserve : ℝ} {nonnegative : 0 ≤ reserve} (enough : 4 ≤ reserve)
    (D : PreparedReferenceData A reserve nonnegative) (path : ∀ i, (D.reference.test i).path = (A.test i).path)
    (shape : LeftSlack.BlockShape F) :
    ∃ (H : RateThreshold m), CommonFar A H ∧
      ∀ i (v a : ℝ), (A.test i).geometry.commonStart < v → (A.test i).geometry.commonStart < a →
        H.Ready (A.test i).path v → |a - v| ≤ 1 →
        G.wide.value (packetRealSourcePath (A.test i) a) = G.branch.value (packetRealSourcePath (A.test i) a) ∧
        (A.test i).path.referenceBackground a = W.chart.realBackgroundFunction
          (realOrdinaryGraphInput (packetRealSourcePath (A.test i) a) (G.branch.value (packetRealSourcePath (A.test i) a))) := by
  obtain ⟨H, common, inside⟩ := fam.exists_inside fit
  obtain ⟨H', common', ready⟩ := D.exists_ready_window path shape common (span := 1) zero_le_one (by linarith)
  refine ⟨H', common', fun i v a pastV pastA hit close => ?_⟩
  have cut : (A.test i).workingAnchor - R.backstep < a := (A.test i).geometry_backstep.symm.trans_lt pastA
  have atColumn : H.Ready (A.test i).path a := ready i v pastV hit a (by linarith [(abs_le.mp close).1])
  have ray := (A.test i).root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero true cut
  obtain ⟨rayDom, range⟩ := (A.test i).room_ordinary_range ray
  rw [(A.test i).ordinary.real_agreement a rayDom] at range
  have source := inside i a cut.le atColumn range
  have actual : packetRealSourcePath (A.test i) a ∈ G.actual.problem.sourceDomain := by
    rw [G.source]
    exact ⟨σ.ordinary_box source.1, oldFree source.2.1, source.2.2⟩
  have eq := G.same _ actual
  exact ⟨eq.symm, by rw [eq]; exact fam.references i a cut source⟩

#print axioms SheetGraph.exists_prepared_column_curve
#print axioms PreparedReferenceData.exists_ready_window
#print axioms SheetGraph.exists_prepared_wide_column_background
#print axioms SheetGraph.exists_prepared_column_branch

end Hilbert16.CleanRoom
