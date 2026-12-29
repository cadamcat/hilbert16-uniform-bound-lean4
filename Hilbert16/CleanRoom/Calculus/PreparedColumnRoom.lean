import Hilbert16.CleanRoom.Calculus.PreparedColumnCurve
import Hilbert16.CleanRoom.Calculus.PreparedTrialTubesInRoom
/-! # The common ordinary room and real curve for paired column trials

For the required order, choose the ordinary room before any family.
Far in a literal earlier preparation, it fits the trial centre and
bounds the real derivative on the segment between its two columns.
Source: `03-separation.tex:91–124,149–172`; `04-calculus.tex:46–77,101–127,795–855`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open scoped ContDiff

variable {Tag T₀ T₁ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {b₀ : Space n₀} {u : Space q} {C₀ : PacketCore T₀ F n₀ b₀} {C₁ : PacketCore T₁ F n b}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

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

end Hilbert16.CleanRoom
