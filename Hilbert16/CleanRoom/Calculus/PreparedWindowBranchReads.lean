import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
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
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedWindowBranchClass
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBandReads
import Hilbert16.CleanRoom.Calculus.WindowSideReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The equations of a square at prepared sheet targets
Source: `04-calculus.tex:46–77,95–122,663–709,795–855,948–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- Read the equations, real marks and side contour at every ready sheet
target on the reading family. The reference needs the angular room controls
of the old law and the terminal seam receipt at the usable targets. -/
theorem exists_preparedWindowBranchReads {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J)
    (Q : PacketRequest m (n + q) k (Fin.append b u))
    (shape : LeftSlack.BlockShape F) {reserve span step : ℝ}
    (span0 : 0 < span) (step0 : 0 ≤ step) (enough : span + step + 1 < reserve)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power weight₀ power₀ outer : ℝ}
    {sideR back leadR : ℝ} {join : Fin m → ℝ} {jetsR : ℕ} {boxR : Set (ComplexSpace (n + q))}
    (reads : JointWindowBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q sideR back join jetsR boxR leadR)
    (boxRopen : IsOpen boxR) (boxRbase : Blueprint.complexify (Fin.append b u) ∈ boxR)
    {sideI leadI β : ℝ} {ceiling : Fin m → ℝ} {jetsI : ℕ} {boxI : Set (ComplexSpace (n + q))}
    (inside : WindowInsideSideIn W.chart mark order power weight₀ power₀ outer ceiling sideI leadI jetsI β boxI)
    (boxIopen : IsOpen boxI) (boxIbase : Blueprint.complexify (Fin.append b u) ∈ boxI)
    (backStep : back ≤ step) (sideStep : leadI ≤ step) (spanR : leadR < span) (spanI : leadI < span) :
    ∃ N₂ : Set (Space (n + q)), IsOpen N₂ ∧ Fin.append b u ∈ N₂ ∧
      ∀ {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ},
      X.square.BranchTestJetsIn room B (J + 2) N₁ jets₂ ρ → ∃ jets : ℕ,
      ∀ (R : PacketRequest m n k b),
      R.backstep + reserve < Q.backstep → R.backstep + reserve < β →
      sideR ≤ R.minimumSideWeight → sideI ≤ R.minimumSideWeight → weight₀ ≤ R.minimumSideWeight →
      (∀ j, R.maximumJoinEpsilon j ≤ join j) → (∀ j, 4 * R.maximumJoinEpsilon j ≤ ceiling j) →
      ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
      (P : PreparedBeforeData A reserve nonnegative),
      jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) → P.reference.InAngularRooms →
      (∀ i, (P.reference.test i).geometry.sidePower = (A.test i).geometry.sidePower) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      (∀ i sign (j : Fin m), j.val + 1 = m →
        ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe) →
      ∀ E : ℝ, 0 ≤ E → ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
        ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            far.Ready (A.test i).path z.re → BranchColumn W.chart room B N₁ (A.test i) z.re →
            Fin.append ((A.test i).ordinary.real_reference z.re) (B.value (packetRealSourcePath (A.test i) z.re)) ∈ N₂ →
            ∀ v : ComplexSpace q, ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤
                E * |z.im| ^ (J + 3) →
              (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
                W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                  (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
              (∀ c, ∃ r : RepresentativeAt ((S.tuple.core c).raw sign ⟨j.castSucc, 0⟩)
                  (mark (A.test i).path.freeLog sign j) (ordinaryGraphInput ((A.test i).input z) v),
                BandRead (S.tuple.core c) Q M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
                (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
                    signedHeight sign z →
                  BandSeam (S.tuple.core c) Q (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))
                    (mark (A.test i).path.freeLog) r ∧ OwnSeam W.chart (S.tuple.core c) Q M p (mark (A.test i).path.freeLog) r)) ∧
              ((A.test i).geometry.sidePower ≤ outer →
                InsideSide W.chart weight₀ power₀ sign j (mark (A.test i).path.freeLog sign j)
                  (ordinaryGraphInput ((A.test i).input z) v)) := by
  obtain ⟨N₂, openN₂, inN₂, plan⟩ :=
    exists_preparedWindowBranchReadsForClass (mark := mark) (power := power) (weight₀ := weight₀)
      (power₀ := power₀) (outer := outer) (jetsR := jetsR) (jetsI := jetsI) X anchors room B orders
      shape span0 step0 enough boxRopen boxRbase boxIopen boxIbase
  refine ⟨N₂, openN₂, inN₂, fun branch => ?_⟩
  obtain ⟨jets, ready⟩ := plan branch
  exact ⟨jets, ready Q reads inside backStep sideStep spanR spanI⟩

/-- Choose a real box for the prepared equation reads from the ordinary
interpolation neighbourhood. The resulting read serves the whole range of
the chosen family after its reading cut. -/
theorem exists_preparedWindowBranchPointReads {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J)
    (Q : PacketRequest m (n + q) k (Fin.append b u))
    (shape : LeftSlack.BlockShape F) {reserve span step : ℝ}
    (span0 : 0 < span) (step0 : 0 ≤ step) (enough : span + step + 1 < reserve)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power weight₀ power₀ outer : ℝ}
    {sideR back leadR : ℝ} {join : Fin m → ℝ} {jetsR : ℕ} {boxR : Set (ComplexSpace (n + q))}
    (reads : JointWindowBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q sideR back join jetsR boxR leadR)
    (boxRopen : IsOpen boxR) (boxRbase : Blueprint.complexify (Fin.append b u) ∈ boxR)
    {sideI leadI β : ℝ} {ceiling : Fin m → ℝ} {jetsI : ℕ} {boxI : Set (ComplexSpace (n + q))}
    (inside : WindowInsideSideIn W.chart mark order power weight₀ power₀ outer ceiling sideI leadI jetsI β boxI)
    (boxIopen : IsOpen boxI) (boxIbase : Blueprint.complexify (Fin.append b u) ∈ boxI)
    (backStep : back ≤ step) (sideStep : leadI ≤ step) (spanR : leadR < span) (spanI : leadI < span) :
    ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
      ∀ (R : PacketRequest m n k b),
      R.backstep + reserve < Q.backstep → R.backstep + reserve < β →
      sideR ≤ R.minimumSideWeight → sideI ≤ R.minimumSideWeight → weight₀ ≤ R.minimumSideWeight →
      (∀ j, R.maximumJoinEpsilon j ≤ join j) → (∀ j, 4 * R.maximumJoinEpsilon j ≤ ceiling j) →
      ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
      (P : PreparedBeforeData A reserve nonnegative),
      jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) → P.reference.InAngularRooms →
      (∀ i, (P.reference.test i).geometry.sidePower = (A.test i).geometry.sidePower) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      (∀ i sign (j : Fin m), j.val + 1 = m →
        ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe) →
      ∀ E : ℝ, 0 ≤ E → ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
              far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep ≤ z.re →
              BranchColumn W.chart room B V (A.test i) z.re →
              ∀ v : ComplexSpace q, ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
                (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
                  W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                    (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
                (∀ c, ∃ r : RepresentativeAt ((S.tuple.core c).raw sign ⟨j.castSucc, 0⟩)
                    (mark (A.test i).path.freeLog sign j) (ordinaryGraphInput ((A.test i).input z) v),
                  BandRead (S.tuple.core c) Q M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
                  (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
                      signedHeight sign z →
                    BandSeam (S.tuple.core c) Q (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))
                      (mark (A.test i).path.freeLog) r ∧ OwnSeam W.chart (S.tuple.core c) Q M p (mark (A.test i).path.freeLog) r)) ∧
                (weight₀ ≤ (A.test i).geometry.sideWeight → (A.test i).geometry.sidePower ≤ outer →
                  InsideSide W.chart weight₀ power₀ sign j (mark (A.test i).path.freeLog sign j)
                    (ordinaryGraphInput ((A.test i).input z) v)) := by
  obtain ⟨V, jets, openV, inV, plan⟩ :=
    exists_preparedWindowBranchPointReadsForClass (mark := mark) (power := power) (weight₀ := weight₀)
      (power₀ := power₀) (outer := outer) (jetsR := jetsR) (jetsI := jetsI) X anchors room B orders
      shape span0 step0 enough boxRopen boxRbase boxIopen boxIbase
  exact ⟨V, jets, openV, inV, plan Q reads inside backStep sideStep spanR spanI⟩

#print axioms exists_preparedWindowBranchReads
#print axioms exists_preparedWindowBranchPointReads

end Hilbert16.CleanRoom
