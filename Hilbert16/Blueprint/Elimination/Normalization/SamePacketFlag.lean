import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport

/-!
# `SamePacketFlag`

One declaration of `Hilbert16.Blueprint.Elimination.Normalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A smaller ordinary neighborhood keeps the same independent free-input
domain, selected lifts and actual flag backgrounds.
Source: `05-elimination.tex:35–39,691–705`. -/
structure SamePacketFlag (P Q : RealPacketField Tag F n b) where
  ordinary_subset : Q.core.ordinaryDomain ⊆ P.core.ordinaryDomain
  free_eq : Q.core.freeDomain = P.core.freeDomain
  domain_subset : Q.core.realDomain ⊆ P.core.realDomain
  background_atlas : Q.core.backgroundAtlas = P.core.backgroundAtlas
  background : Q.core.background = P.core.background
  logarithm : Q.core.logarithm = P.core.logarithm
  lift : ∀ x ∈ Q.core.realDomain, Q.core.realLift x = P.core.realLift x
  scale : ∀ x ∈ Q.core.realDomain, Q.scale x = P.scale x
