import Hilbert16.Blueprint.Pending.NarrowingStartColumns.Part1
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Hilbert16.Separation.ClockValue

/-!
# `Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade`, part 1

Lines 30–295 of `Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade`, split so that the modules of the development form an acyclic import graph.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The bounded-slope consequence retains all slopes down to zero; central
estimates are uniform on every fixed compact positive slope interval.
Source: 03-separation.tex:921–942. -/
structure BoundedSlopeSuppression (G : CoupledFamily A E p ell) (B : CoupledProxyFamily G) where
  fringe : ∀ M : ℝ, 0 < M → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∃ H : CoupledFarThreshold G,
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
        precedingSlope (A.test i).path p hp z.re ≤ M →
        ‖B.value i z‖ ≤ K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re)
  central : ∀ low high : ℝ, 0 < low → low ≤ high → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∃ H : CoupledFarThreshold G,
      ∀ i (hp : 0 < p.val) z, z ∈ centralCoupledTargets B i →
        (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
        low ≤ precedingSlope (A.test i).path p hp z.re →
        precedingSlope (A.test i).path p hp z.re ≤ high →
        ‖B.value i z‖ ≤ K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re)

/-- The first large-slope estimate is central and has a smaller exponential
scale than the eventual preceding-fringe estimate.
Source: 03-separation.tex:944–957. -/
structure LargeSlopeCentralSuppression (G : CoupledFamily A E p ell)
    (B : CoupledProxyFamily G) where
  slopeThreshold : ℝ
  slopeThreshold_positive : 0 < slopeThreshold
  precision : ℝ
  precision_positive : 0 < precision
  far : CoupledFarThreshold G
  bound : ∀ i (hp : 0 < p.val) z, z ∈ centralCoupledTargets B i →
    (A.test i).workingAnchor ≤ z.re → far.threshold.Ready (A.test i).path z.re →
    slopeThreshold ≤ precedingSlope (A.test i).path p hp z.re →
    ‖B.value i z‖ ≤ Real.exp
      (-Real.exp (precision * (A.test i).path.referenceLog (previousLevel p hp) z.re))

/-- The upgrade concerns the actual outer raw packet at its selected prefix,
through the more vertical collar and its entire subsequent owning fringe.
It is asserted a fixed distance `anchorMargin` beyond each member's working
anchor: the rectangle around a target has a short left extension and its
left and horizontal edges use the central estimate left of the target, which
the slope estimates supply only beyond the anchor; every farther point is a
target for its own anchor.
Source: 03-separation.tex:901–907,959–977,1038–1058,1396–1407. -/
structure PrecedingTransitionUpgrade (G : CoupledFamily A E p ell)
    (B : CoupledProxyFamily G) where
  constant : ℝ
  constant_positive : 0 < constant
  precision : ℝ
  precision_positive : 0 < precision
  anchorMargin : ℝ
  anchorMargin_nonnegative : 0 ≤ anchorMargin
  far : CoupledFarThreshold G
  bound : ∀ i sign (hp : 0 < p.val) z,
    z ∈ precedingFringeTargets B i sign hp →
    (A.test i).workingAnchor + anchorMargin ≤ z.re →
    far.threshold.Ready (A.test i).path z.re →
    ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
      constant * Real.exp (-precision * (A.test i).path.joinCost (previousLevel p hp) z.re)

/-- The paths of the members follow the free continuation rules at a free
preceding node. Source: 02-flags.tex:288–336,389–392; 03-separation.tex:959–977. -/
def ControlledPacketTests.PrecedingFreeRules
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (p : Fin m) : Prop :=
  ∀ (i : ι) (hp : 0 < p.val) (t : Fin k),
    F.freeNode t = previousLevel p hp →
    ∃ (seq : FlagSequence F) (q : ℕ) (backstep : ℝ) (tuning : Fin k → ℝ),
      FreeNodeRule seq q (A.test i).path backstep tuning t

namespace Packages

end Packages
