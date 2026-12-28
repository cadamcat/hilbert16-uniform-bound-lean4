import Hilbert16.Blueprint.FlagCalculus.OwningFiniteSums
import Hilbert16.Blueprint.FlagCalculus.OwningResidualConstruction.ActualOwningResidual
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.PacketComplexTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagCalculus.TubeCoherence
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `OwningResidualConstruction`

One declaration of `Hilbert16.Blueprint.FlagCalculus.OwningResidualConstruction`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem} {O : PacketRequest m n k b} {U : PacketTest F n b O}
  {sign : Bool} {band : Fin m} {z : ℂ} {budget : ℝ}
  {selected : FiniteOwningTruncations P sign band budget}
  {N r broadOrder : ℕ} {M L broadConstant C precision : ℝ}

namespace ActualOwningResidual

variable {accuracy candidateBound prefactor : ℝ}
  {V : ActualFiniteOwningPair S R B U sign band z budget selected N r broadOrder
    M L broadConstant C precision}
  {T : OwningCorrectionTruncation selected.seeds accuracy} {order : ℕ}
  (D : ActualOwningResidual V T order candidateBound prefactor)

end ActualOwningResidual

/-- The finite old seed depth, complete correction truncation and working
orders are fixed before controlled families. Family constants and starts
are fixed before any actual band sample. All samples use genuine real
reference backgrounds and the original finite old source access.
Source: 04-calculus.tex:795–855,1012–1073. -/
structure OwningResidualConstruction
    {K : SheetComparisonTubeConstruction P B.value}
    {T : PacketComplexTrialConstruction S R B K}
    (C₀ : FiniteOwningRoomConstruction S R B K T) where
  work : PacketRequest m n k b → ℝ → PacketRequest m n k b
  refines : ∀ (O : PacketRequest m n k b) (accuracy : ℝ), O.Refines (work O accuracy)
  jet_order : ∀ (O : PacketRequest m n k b) (accuracy : ℝ), O.jetOrder ≤ (work O accuracy).jetOrder
  depth : PacketRequest m n k b → ℝ → ℝ
  depth_positive : ∀ O accuracy, 0 < depth O accuracy
  depth_exceeds : ∀ O accuracy, accuracy < depth O accuracy
  terms : ∀ O accuracy sign band, OwningCorrectionTruncation
    (C₀.selected (work O accuracy) (depth O accuracy) sign band).seeds accuracy
  order : PacketRequest m n k b → ℝ → ℕ
  order_coherence : ∀ O accuracy, K.order < order O accuracy
  construct : ∀ (O : PacketRequest m n k b) (accuracy : ℝ), 0 < accuracy →
    ∀ (N : ℕ), order O accuracy ≤ N → ∀ (ι : Type)
      (A : ControlledPacketTests F b
        (K.plan (T.prepare (C₀.prepare (work O accuracy) (depth O accuracy)) N)).working ι),
      A.Covers (K.plan (T.prepare (C₀.prepare (work O accuracy) (depth O accuracy)) N)).comparisons →
      ∀ reference : RealImplicitReferenceFamily S R.problem B A,
      ∀ broadConstant : ℝ, 0 < broadConstant →
        ∃ (H : RateThreshold m) (M L seamConstant seamPrecision candidateBound prefactor : ℝ)
          (start : ι → ℝ),
          1 ≤ M ∧ 1 ≤ L ∧ 0 < seamConstant ∧ 0 < seamPrecision ∧
          1 ≤ candidateBound ∧ 0 < prefactor ∧
          (∀ i, max (reference.start i) (A.test i).workingAnchor ≤ start i) ∧
          (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∀ i sign band z, z ∈ ((A.test i).geometry.room sign band).fringe →
            start i < z.re → 0 < signedHeight sign z →
            A.threshold.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
            ∃ V : ActualFiniteOwningPair S R B (A.test i) sign band z (depth O accuracy)
              (C₀.selected (work O accuracy) (depth O accuracy) sign band) N
              (work O accuracy).jetOrder K.tubeOrder M L broadConstant seamConstant seamPrecision,
              Nonempty (ActualOwningResidual V (terms O accuracy sign band)
                O.jetOrder candidateBound prefactor)
