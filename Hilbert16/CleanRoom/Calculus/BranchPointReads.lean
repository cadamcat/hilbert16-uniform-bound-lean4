import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common equation reads of one branch family
Source: `04-calculus.tex:46–77,95–122,663–709,795–855,948–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

/-- The old equations, the first-band mark and the side contour for one
family of tests and its Taylor tubes over the real branch. -/
def BranchPointReads {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (Q : PacketRequest m (n + q) k (Fin.append b u))
    (J : ℕ) (weight₀ power₀ outer : ℝ) (N : Set (Space n)) (lead : ℝ)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) : Prop :=
  ∀ E : ℝ, 0 ≤ E → ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
    ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
        far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep + lead ≤ z.re →
        BranchColumn W.chart room B N (A.test i) z.re →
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
              (ordinaryGraphInput ((A.test i).input z) v))

end Hilbert16.CleanRoom
