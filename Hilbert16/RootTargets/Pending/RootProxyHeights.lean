import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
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
namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

/- Proof sketch. `hdom := B.full_forward i helig col hcol` puts the real
point `(col : ℂ)` in `B.domain i`. Nonempty: the witness
`⟨B.x i col, col, subset_closure hdom, by simp, rfl⟩`. Bounded above by
`B.comparison * (A.test i).path.scale p col`: for `z ∈ closure (B.domain i)`
with `z.re = col`, `B.barrier_bound i z hz` bounds `B.x i z` (unfold
`CoupledProxyFamily.x`, `CoupledProxyFamily.barrier`), then rewrite `z.re`.
Nonnegative: `le_csSup bdd ⟨col, ...⟩` and `(B.positive i col hdom).le`. -/
/-- Left heights at a column of an eligible backstep window are bounded,
nonempty and have nonnegative supremum.
Source: 03-separation.tex:807–848,888–898. -/
theorem rootProxy_heights
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (i : ι)
    (helig : (A.test i).BackstepEligible B.far.threshold)
    (col : ℝ) (hcol : (A.test i).workingAnchor - R.backstep + 1 ≤ col)
    (hmargin : 0 < p.val → (A.test i).geometry.commonStart + 1 ≤ col) :
    BddAbove (leftProxyHeights B i col) ∧
      (leftProxyHeights B i col).Nonempty ∧
      0 ≤ sSup (leftProxyHeights B i col) := by
  have hdom : (col : ℂ) ∈ B.domain i := B.full_forward_of_eligible i helig col hcol hmargin
  have hbdd : BddAbove (leftProxyHeights B i col) := by
    refine ⟨B.comparison * (A.test i).path.scale p col, ?_⟩
    rintro x ⟨z, hz, hzre, rfl⟩
    have hbound := B.barrier_bound i z hz
    rwa [hzre] at hbound
  have hwit : B.x i (col : ℂ) ∈ leftProxyHeights B i col :=
    ⟨(col : ℂ), subset_closure hdom, Complex.ofReal_re col, rfl⟩
  refine ⟨hbdd, ⟨B.x i (col : ℂ), hwit⟩, ?_⟩
  exact (B.positive i (col : ℂ) hdom).le.trans (le_csSup hbdd hwit)

end Hilbert16.RootTargets
