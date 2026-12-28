import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `UniformPositivePacketBounds`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Positive`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Common differentiated bounds for a finite controlled family. Accuracy
thresholds are numerical rate/gap thresholds with the family's existing
expressions; they do not assert a common return time to every ordinary box.
Source: 04-calculus.tex:197–205,540–558,561–605. -/
structure UniformPositivePacketBounds (C : PacketCore Tag F n b)
    (limit : ComplexSpace n → ℂ) (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) where
  constant : ℝ
  constant_positive : 0 < constant
  precision : ℝ
  precision_positive : 0 < precision
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- The cleaned zero prefix is available on the ready part of the band.
  Source: 04-calculus.tex:46–77,197–205,569–586. -/
  zero_coverage : ∀ i sign j,
    (A.test i).admittedRegion threshold sign j .band ⊆ (E i).domain sign ⟨j.castSucc, 0⟩
  ordinary_bound : ∀ word ∈ R.derivatives, OrdinaryDerivativeWord word →
    ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j →
    (A.test i).workingAnchor ≤ z.re → threshold.Ready (A.test i).path z.re →
      ‖((E i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ constant
  ordinary_convergence : ∀ word ∈ R.derivatives, OrdinaryDerivativeWord word →
    ∀ η : ℝ, 0 < η → ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j →
      (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
        ‖((E i).raw sign ⟨j.castSucc, 0⟩).jet word z -
          complexIndependentJet word (ordinaryCoefficientExtension limit) ((A.test i).input z)‖ ≤ η
  free_decay : ∀ word ∈ R.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
    ∀ weight η : ℝ, 0 < η → ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j, j ≤ F.freeNode l → ∀ z, z ∈ usablePacketBand (A.test i) sign j →
      (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
        Real.exp (weight * (A.test i).path.referenceLog (F.freeNode l) z.re) *
          ‖((E i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ η
  adjacent_difference : ∀ word ∈ R.derivatives, ∀ i sign j z,
    z ∈ ((A.test i).geometry.room sign j).fringe →
    (A.test i).workingAnchor ≤ z.re → threshold.Ready (A.test i).path z.re →
      ‖((E i).raw sign ⟨j.castSucc, 0⟩).jet word z -
        nextZeroPrefixJet (E i) limit sign j word z‖ ≤ constant * Real.exp
          (-precision * (((A.test i).geometry.determination sign j).scale j z).re)
