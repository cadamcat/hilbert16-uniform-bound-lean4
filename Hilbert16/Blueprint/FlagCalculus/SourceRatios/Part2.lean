import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.Sources.CoupledGrowthPropagation
import Hilbert16.Blueprint.FlagCalculus.Sources.CoupledHolomorphicProxies
import Hilbert16.Blueprint.FlagCalculus.Sources.SeparationSourceEnvelope
import Hilbert16.Blueprint.FlagCalculus.SourcesData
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

/-!
# `Hilbert16.Blueprint.FlagCalculus.SourceRatios`, part 2

Lines 162–174 of `Hilbert16.Blueprint.FlagCalculus.SourceRatios`, split so that the modules of the development form an acyclic import graph.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

namespace Packages

end Packages

/-- The envelope, proxy, growth and ratio outputs compose for the same
actual coupled family, without replacing its current-background formulas. -/
theorem coupled_analytic_estimates (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ S : CoupledSourceEnvelope G, ∃ B : CoupledProxyFamily G,
      Nonempty (CoupledGrowth G) ∧ ∃ growth : CoupledProxyGrowth G B,
        Nonempty (CoupledSourceRatios G B) := by
  let S := (Packages.separation_source_envelope G Q).some
  let B := (coupled_holomorphic_proxies G Q S).some
  obtain ⟨raw, proxy⟩ := coupled_growth_propagation G Q B
  let growth := proxy.some
  exact ⟨S, B, raw, growth, Packages.separation_source_ratios G Q S B growth⟩
