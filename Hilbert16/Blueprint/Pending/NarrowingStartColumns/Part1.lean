import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum

/-!
# `Hilbert16.Blueprint.Pending.NarrowingStartColumns`, part 1

Lines 23–46 of `Hilbert16.Blueprint.Pending.NarrowingStartColumns`, split so that the modules of the development form an acyclic import graph.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

-- Proof sketch. `L.heights_nonempty i` gives z ∈ closure (B.domain i) with z.re = L.column i.
-- `B.domain i = fullCoupledDomain (B.narrowing i).geometry p`; a point of it lies in some room
-- domain, whose start is the common start (`common_start`), so B.domain i ⊆ {w | commonStart < w.re}
-- ⊆ {w | commonStart ≤ w.re}, which is closed (`isClosed_le continuous_const Complex.continuous_re`);
-- hence commonStart ≤ z.re = L.column i ≤ workingAnchor (`L.before_anchor i`).

theorem narrowing_commonStart_le_anchor {B : CoupledProxyFamily G}
    {growth : CoupledProxyGrowth G B} (L : CoupledLeftColumns G B growth) (i : ι) :
    (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor := by
  obtain ⟨x, hx⟩ := L.heights_nonempty i
  obtain ⟨z, hz, hzre, _⟩ := hx
  have hdomain : B.domain i ⊆
      {w : ℂ | (B.narrowing i).geometry.commonStart ≤ w.re} := by
    intro w hw
    change w ∈ fullCoupledDomain (B.narrowing i).geometry p at hw
    obtain ⟨sign, hsign⟩ := hw
    obtain ⟨j, _, hroom, _⟩ := hsign
    have hstart : ((B.narrowing i).geometry.room sign j).start < w.re := hroom.1
    exact le_of_lt (by simpa only [(B.narrowing i).geometry.common_start sign j] using hstart)
  have hclosed : IsClosed
      {w : ℂ | (B.narrowing i).geometry.commonStart ≤ w.re} :=
    isClosed_le continuous_const Complex.continuous_re
  have hclosure : closure (B.domain i) ⊆
      {w : ℂ | (B.narrowing i).geometry.commonStart ≤ w.re} :=
    closure_minimal hdomain hclosed
  have hcolumn := hclosure hz
  change (B.narrowing i).geometry.commonStart ≤ z.re at hcolumn
  rw [hzre] at hcolumn
  exact hcolumn.trans (L.before_anchor i)
