import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.Sources.SeparationCoupledGrowth
import Hilbert16.Blueprint.FlagCalculus.Sources.SeparationHolomorphicProxies
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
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
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootEnvelope
import Hilbert16.RootTargets.RootFamily
/-
Holomorphic proxies, growth and source ratios for a first-band coupling.

The source envelope is the empty-source envelope. The proxy family, its
growth and the source-to-barrier ratios are the frozen analytic outputs
for that controlled coupling.
Source: 03-separation.tex:321–500,522–795,1376–1394.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Proxy, growth and source ratios for one first-band coupling. -/
structure RootAnalyticPackage
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    {p : Fin m} (hp : p.val = 0)
    (B : DifferentiatedPacketBounds A E)
    (U : FirstBandUniformData A E B) where
  proxy : CoupledProxyFamily (rootCoupledFamily A E hp U.raw_root B)
  growth : CoupledProxyGrowth (rootCoupledFamily A E hp U.raw_root B) proxy
  ratios : CoupledSourceRatios (rootCoupledFamily A E hp U.raw_root B) proxy

/-- The frozen analytic outputs on the empty-source first-band envelope. -/
def rootAnalyticPackage
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    {p : Fin m} (hp : p.val = 0)
    (B : DifferentiatedPacketBounds A E)
    (U : FirstBandUniformData A E B) :
    RootAnalyticPackage A E hp B U := by
  let G := rootCoupledFamily A E hp U.raw_root B
  let Q := rootQuantitativeControl A E hp B U
  let S := rootSourceEnvelope A E hp B U
  let proxy := (Packages.separation_holomorphic_proxies G Q S hp).some
  obtain ⟨_, growthNonempty⟩ := Packages.separation_coupled_growth G Q proxy hp
  let growth := growthNonempty.some
  exact {
    proxy := proxy
    growth := growth
    ratios := (Packages.separation_source_ratios G Q S proxy growth).some
  }

#print axioms rootAnalyticPackage

end Hilbert16.RootTargets
