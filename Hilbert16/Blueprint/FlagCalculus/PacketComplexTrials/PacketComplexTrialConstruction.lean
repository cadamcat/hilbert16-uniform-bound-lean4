import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.OldTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.ActualPacketComplexTrial
import Hilbert16.Blueprint.FlagCalculus.PacketRealControls.PacketSourceAdmission
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.SlowRealBranchJets
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealSubrooms
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagCalculus.TrialResiduals
import Hilbert16.Blueprint.FlagCalculus.TubeCoherence
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `PacketComplexTrialConstruction`

One declaration of `Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Fixed broad/coherence orders precede every working Taylor request.
The working family is an actual family for the common-tube plan, so its
later sheets feed that plan's coherence theorem without changing requests.
The actual real source paths must eventually remain in the source room.
Family constants and numerical far thresholds precede all band samples.
Source: 04-calculus.tex:825–855,857–939. -/
structure PacketComplexTrialConstruction (S : RealSquarePacketSystem P)
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    (K : SheetComparisonTubeConstruction P B.value) where
  prepare : PacketRequest m n k b → ℕ → PacketRequest m n k b
  refines : ∀ (O : PacketRequest m n k b) (N : ℕ), O.Refines (K.plan (prepare O N)).working
  jet_order : ∀ (O : PacketRequest m n k b) (N : ℕ),
    N + O.jetOrder + 2 ≤ (K.plan (prepare O N)).working.jetOrder
  coherence_order : ∀ (O : PacketRequest m n k b) (N : ℕ),
    K.order ≤ (K.plan (prepare O N)).working.jetOrder
  numerical : ∀ (O : PacketRequest m n k b) (N : ℕ), K.order < N →
    ∀ (ι : Type) (A : ControlledPacketTests F b (K.plan (prepare O N)).working ι),
    A.Covers (K.plan (prepare O N)).comparisons →
    PacketSourceAdmission R.problem.sourceDomain A →
    ∃ M : ℝ, 1 ≤ M ∧
      ∃ T : RealImplicitPathFamily R.problem N M ι,
        (∀ i u, T.path i u = packetRealSourcePath (A.test i) u) ∧
        (∀ i, (A.test i).workingAnchor ≤ T.start i) ∧ Nonempty (SlowRealBranchJets B T) ∧
        ∀ broadConstant : ℝ, 0 < broadConstant →
          ∃ (H : RateThreshold m) (L C : ℝ) (start : ι → ℝ), 1 ≤ L ∧ 0 < C ∧
            (∀ i, T.start i ≤ start i) ∧
            (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∀ i sign band z, z ∈ usablePacketBand (A.test i) sign band →
              start i < z.re → 0 < signedHeight sign z →
              A.threshold.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
              ∃ V : ActualPacketComplexTrial S R B (A.test i) sign band z N O.jetOrder
                  K.tubeOrder M L broadConstant,
                V.trial.constant ≤ C ∧ V.residual.derivativeConstant ≤ C ∧
                  V.residual.seamConstant ≤ C
