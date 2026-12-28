import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CompletePacketLabel
import Hilbert16.Blueprint.FlagCalculus.Cleanup.PrecedingFringeUse
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `RawZeroFringeEstimate`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Cleanup`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The angular zero-subtree conclusion needed by cleanup, before taking
independent derivatives of a raw coefficient. The ready part of the actual fringe is
covered by the raw evaluation, even when the terminal subtree is zero.
Source: 03-separation.tex:901–907,1045–1058,1211–1287;
04-calculus.tex:504–526. -/
structure RawZeroFringeEstimate (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) where
  constant : ℝ
  constant_positive : 0 < constant
  precision : ℝ
  precision_positive : 0 < precision
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- Use a preceding fringe only in the common comparison window.
  Source: 03-separation.tex:132–147,1335–1354 and 04-calculus.tex:46–77,504–526. -/
  covers : ∀ i u, u ∈ R.domainUses → PrecedingFringeUse u →
    (A.test i).admittedRegion threshold u.sign u.owner .fringe ⊆ (E i).domain u.sign u.label
  estimate : ∀ i u, u ∈ R.domainUses → PrecedingFringeUse u →
    ZeroSubtree C.tree u.label →
    EarlierSubtreesZero C.tree (completePacketLabel u.label) u.label.1.val → ∀ z,
    z ∈ ((A.test i).geometry.room u.sign u.owner).fringe →
    (A.test i).workingAnchor ≤ z.re → threshold.Ready (A.test i).path z.re →
      ‖((E i).raw u.sign u.label).jet [] z‖ ≤
        constant * Real.exp (-precision * (A.test i).path.joinCost u.owner z.re)
