import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PreparedColumnCurve
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedTrialTubesInRoom
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedClosedTrialRoom
import Hilbert16.CleanRoom.Calculus.SolvedSheetRoomFit
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.TerminalModels.StableRealField
/-! # The common ordinary room and real curve for paired column trials

For the required order, choose the ordinary room before any family.
Far in a literal earlier preparation, it fits the trial centre and
bounds the real derivative on the segment between its two columns.
Source: `03-separation.tex:91–124,149–172`; `04-calculus.tex:46–77,101–127,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open scoped ContDiff

variable {Tag T₀ T₁ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {b₀ : Space n₀} {u : Space q} {C₀ : PacketCore T₀ F n₀ b₀} {C₁ : PacketCore T₁ F n b}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The trial conditions and the interval derivative use one fitting ordinary room. -/
theorem SheetGraph.exists_prepared_column_geometry (G : SheetGraph X L weight)
    (one : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : G.SheetRoom)
    (order : ℕ) {radius : ℝ} (radius0 : 0 < radius) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {U : Set (Space n)},
        G.RoomFamily σ A → RoomBox σ R U → R.ordinary.larger ⊆ near → order + 4 ≤ R.jetOrder →
        FrameReferences C₁ A → ∀ {reserve : ℝ} {nonnegative : 0 ≤ reserve},
        4 ≤ reserve → ∀ D : PreparedReferenceData A reserve nonnegative,
        (∀ i, (D.reference.test i).path = (A.test i).path) → LeftSlack.BlockShape F →
        ∃ (H : RateThreshold m) (B : ℝ), CommonFar A H ∧ 0 ≤ B ∧
          (∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            H.Ready (A.test i).path z.re → Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
              (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (Blueprint.complexify (Fin.append b u)) (radius / 3)) ∧
          ∀ i (z a : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < a →
            H.Ready (A.test i).path z → |a - z| ≤ 1 → ∀ t ∈ uIcc z a, ∀ j : Fin (n + q),
              ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) G.wide.value s j) t ∧
              ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) G.wide.value s j : ℂ)) t‖ ≤ B := by
  obtain ⟨near, opened, germ, centre⟩ := G.exists_prepared_readRoom σ radius0
  obtain ⟨U, openU, memU, curve⟩ := G.exists_prepared_column_curve one anchors (C₁ := C₁) (d := order + 4) (by omega)
  obtain ⟨r, r0, ballU⟩ := Metric.isOpen_iff.mp openU b memU
  let N := near ∩ ball (Blueprint.complexify b) r
  refine ⟨N, opened.inter isOpen_ball, ⟨germ, mem_ball_self r0⟩, ?_⟩
  intro R ι A V fam fit sub orders refs reserve nonnegative enough D paths shape
  obtain ⟨Hc, commonC, atCentre⟩ := centre fam fit (sub.trans inter_subset_left)
  have fitU (x : Space n) (hx : Blueprint.complexify x ∈ R.ordinary.larger) : x ∈ U := by
    apply ballU
    have close := (sub hx).2
    simpa only [Metric.mem_ball, dist_eq_norm, Hilbert16.TerminalModels.norm_complexify_sub] using close
  obtain ⟨Hr, B, commonR, B0, atCurve⟩ := curve A enough D paths shape (by omega) orders fam.tuned refs fitU
  refine ⟨⟨Hc.comparisons ++ Hr.comparisons⟩, B, commonC.append commonR, B0, ?_, ?_⟩
  · intro i z sign j usable positive ready
    exact (atCentre i sign j z usable positive ((RateThreshold.ready_append Hc Hr).mp ready).1).2.2
  · intro i z a hz ha ready distance
    exact atCurve i z a hz ha ((RateThreshold.ready_append Hc Hr).mp ready).2 distance

#print axioms SheetGraph.exists_prepared_column_geometry

/-- The far paired columns read the limiting graph preimage of the
trial ball within the branch neighbourhood. The real parts of the
caller's box also lie in the domain of the paired curve estimate.
Source: `04-calculus.tex:46–77,101–127,795–855`. -/
theorem SheetGraph.exists_prepared_column_geometry_atLimitPreimage (G : SheetGraph X L weight)
    (one : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : G.SheetRoom)
    (order : ℕ) {radius : ℝ} (radius0 : 0 < radius) :
    ∃ (κ : ℝ) (curveRoom : Set (Space n)), 0 < κ ∧ IsOpen curveRoom ∧ b ∈ curveRoom ∧
      let near := (ball (Blueprint.complexify b) κ ∩
        (L.complexDomain ∩ L.complexInput ⁻¹' ball (Blueprint.complexify (Fin.append b u)) (radius / 3))) ∩
        {z : ComplexSpace n | (fun j => (z j).re) ∈ curveRoom}
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {U : Set (Space n)},
        G.RoomFamily σ A → RoomBox σ R U → closure R.ordinary.larger ⊆ near → order + 4 ≤ R.jetOrder →
        FrameReferences C₁ A → ∀ {reserve : ℝ} {nonnegative : 0 ≤ reserve},
        4 ≤ reserve → ∀ D : PreparedReferenceData A reserve nonnegative,
        (∀ i, (D.reference.test i).path = (A.test i).path) → LeftSlack.BlockShape F →
        ∃ (H : RateThreshold m) (B : ℝ), CommonFar A H ∧ 0 ≤ B ∧
          (∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            H.Ready (A.test i).path z.re → Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
              (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (Blueprint.complexify (Fin.append b u)) (radius / 3)) ∧
          ∀ i (z a : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < a →
            H.Ready (A.test i).path z → |a - z| ≤ 1 → ∀ t ∈ uIcc z a, ∀ j : Fin (n + q),
              ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) G.wide.value s j) t ∧
              ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) G.wide.value s j : ℂ)) t‖ ≤ B := by
  obtain ⟨κ, κ0, opened, germ, centre⟩ := G.exists_prepared_readRoom_atLimitPreimage σ radius0
  obtain ⟨U, openU, memU, curve⟩ := G.exists_prepared_column_curve one anchors (C₁ := C₁) (d := order + 4) (by omega)
  let realPart : ComplexSpace n → Space n := fun z j => (z j).re
  have realContinuous : Continuous realPart :=
    continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
  have realComplexify (x : Space n) : realPart (Blueprint.complexify x) = x := by
    funext j
    exact Complex.ofReal_re (x j)
  refine ⟨κ, U, κ0, openU, memU, opened.inter (openU.preimage realContinuous), ⟨germ, ?_⟩, ?_⟩
  · change realPart (Blueprint.complexify b) ∈ U
    rwa [realComplexify]
  intro R ι A V fam fit sub orders refs reserve nonnegative enough D paths shape
  obtain ⟨Hc, commonC, atCentre⟩ := centre fam fit (sub.trans inter_subset_left)
  have fitU (x : Space n) (hx : Blueprint.complexify x ∈ R.ordinary.larger) : x ∈ U := by
    have held := (sub (subset_closure hx)).2
    change realPart (Blueprint.complexify x) ∈ U at held
    rwa [realComplexify] at held
  obtain ⟨Hr, B, commonR, B0, atCurve⟩ := curve A enough D paths shape (by omega) orders fam.tuned refs fitU
  refine ⟨⟨Hc.comparisons ++ Hr.comparisons⟩, B, commonC.append commonR, B0, ?_, ?_⟩
  · intro i z sign j usable positive ready
    exact (atCentre i sign j z usable positive ((RateThreshold.ready_append Hc Hr).mp ready).1).2.2
  · intro i z a hz ha ready distance
    exact atCurve i z a hz ha ((RateThreshold.ready_append Hc Hr).mp ready).2 distance

/-- The fitted closed box supplies the trial centres and the real portion
of the same box lies in the domain of the paired curve estimate.
Source: `04-calculus.tex:46–77,101–127,795–855`. -/
theorem SheetGraph.exists_prepared_column_geometry_of_closedLimitImage (G : SheetGraph X L weight)
    (one : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : G.SheetRoom)
    (order : ℕ) {radius : ℝ} (radius0 : 0 < radius) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {U : Set (Space n)},
        G.RoomFamily σ A → RoomBox σ R U → closure R.ordinary.larger ⊆ near → order + 4 ≤ R.jetOrder →
        FrameReferences C₁ A → ∀ {reserve : ℝ} {nonnegative : 0 ≤ reserve},
        4 ≤ reserve → ∀ D : PreparedReferenceData A reserve nonnegative,
        (∀ i, (D.reference.test i).path = (A.test i).path) → LeftSlack.BlockShape F →
        ∃ (H : RateThreshold m) (B : ℝ), CommonFar A H ∧ 0 ≤ B ∧
          (∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            H.Ready (A.test i).path z.re → Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
              (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (Blueprint.complexify (Fin.append b u)) (radius / 3)) ∧
          ∀ i (z a : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < a →
            H.Ready (A.test i).path z → |a - z| ≤ 1 → ∀ t ∈ uIcc z a, ∀ j : Fin (n + q),
              ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) G.wide.value s j) t ∧
              ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) G.wide.value s j : ℂ)) t‖ ≤ B := by
  obtain ⟨κ, curveRoom, _, _, _, opened, germ, read⟩ :=
    G.exists_prepared_column_geometry_atLimitPreimage (C₁ := C₁) one anchors σ order radius0
  exact ⟨_, opened, germ, read⟩

#print axioms SheetGraph.exists_prepared_column_geometry_atLimitPreimage
#print axioms SheetGraph.exists_prepared_column_geometry_of_closedLimitImage

/-- Use one fitted probe for the primary real centres and the paired
column data. The branch and real derivative neighbourhoods are fixed
before the caller's compact box and the earlier ambient are supplied.
Source: `04-calculus.tex:46–77,101–127,663–709,795–869`. -/
theorem SheetGraph.exists_prepared_columnProbe_aroundCaller (G : SheetGraph X L weight)
    (one : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : G.SheetRoom)
    (order : ℕ) :
    ∃ (κ : ℝ) (curveRoom : Set (Space n)), 0 < κ ∧ IsOpen curveRoom ∧ b ∈ curveRoom ∧
      ∀ {V : Set (ComplexSpace (n + q))}, IsOpen V → Convex ℝ V →
        ∀ {R : PacketRequest m n k b},
          closure R.ordinary.larger ⊆
            ball (Blueprint.complexify b) κ ∩ (L.complexDomain ∩ L.complexInput ⁻¹' V) →
          (∀ x : Space n, Blueprint.complexify x ∈ R.ordinary.larger → x ∈ curveRoom) →
          ∃ probe : OrdinaryRoom (n + q) (Fin.append b u),
            closure probe.larger ⊆ V ∧
            ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {U : Set (Space n)},
              G.RoomFamily σ A → RoomBox σ R U → order + 4 ≤ R.jetOrder →
              FrameReferences C₁ A → ∀ {reserve : ℝ} {nonnegative : 0 ≤ reserve},
              4 ≤ reserve → ∀ D : PreparedReferenceData A reserve nonnegative,
              (∀ i, (D.reference.test i).path = (A.test i).path) → LeftSlack.BlockShape F →
              ∃ (H : RateThreshold m) (B : ℝ), CommonFar A H ∧ 0 ≤ B ∧
                (∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
                  H.Ready (A.test i).path z.re →
                  BranchColumn W.chart G.room G.wide U (A.test i) z.re ∧
                  packetRealSourcePath (A.test i) z.re ∈ σ.realDomain ∧
                  Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
                    (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller) ∧
                ∀ i (z a : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < a →
                  H.Ready (A.test i).path z → |a - z| ≤ 1 → ∀ t ∈ uIcc z a, ∀ j : Fin (n + q),
                    ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) G.wide.value s j) t ∧
                    ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) G.wide.value s j : ℂ)) t‖ ≤ B := by
  obtain ⟨κ, κ0, pick⟩ := G.exists_preparedProbe_aroundCaller σ
  obtain ⟨U, openU, memU, curve⟩ := G.exists_prepared_column_curve one anchors (C₁ := C₁) (d := order + 4) (by omega)
  refine ⟨κ, U, κ0, openU, memU, ?_⟩
  intro V opened convex R callerFit fitU
  obtain ⟨probe, probeFit, trialRead⟩ := pick opened convex (R := R) callerFit
  refine ⟨probe, probeFit, ?_⟩
  intro ι A realRoom fam fit orders refs reserve nonnegative enough D paths shape
  obtain ⟨Hc, commonC, atCentre⟩ := trialRead fam fit
  obtain ⟨Hr, B, commonR, B0, atCurve⟩ := curve A enough D paths shape (by omega) orders fam.tuned refs fitU
  refine ⟨⟨Hc.comparisons ++ Hr.comparisons⟩, B, commonC.append commonR, B0, ?_, ?_⟩
  · intro i sign j z usable positive ready
    exact atCentre i sign j z usable positive ((RateThreshold.ready_append Hc Hr).mp ready).1
  · intro i z a hz ha ready distance
    exact atCurve i z a hz ha ((RateThreshold.ready_append Hc Hr).mp ready).2 distance

#print axioms SheetGraph.exists_prepared_columnProbe_aroundCaller

end Hilbert16.CleanRoom
