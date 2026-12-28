import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `ProductRestriction`

One declaration of `Hilbert16.Blueprint.Elimination.ProductRestriction`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Elimination Filter
open scoped Topology

namespace Elimination

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- `Q` is `P` restricted to the product of the ordinary room `U` and the free
room `W`: only the real domain shrinks; trees, values, lifts, logarithms,
backgrounds and scales are those of `P`.
Source: `04-calculus.tex:46–77`; `05-elimination.tex:35–39,691–705`. -/
structure ProductRestriction (P Q : RealPacketField Tag F n b)
    (U : Set (Space n)) (W : Set (Space k)) : Prop where
  ordinary_eq : Q.core.ordinaryDomain = U
  free_eq : Q.core.freeDomain = W
  domain_subset : Q.core.realDomain ⊆ P.core.realDomain
  background_atlas : Q.core.backgroundAtlas = P.core.backgroundAtlas
  background : Q.core.background = P.core.background
  logarithm : Q.core.logarithm = P.core.logarithm
  lift : ∀ x ∈ Q.core.realDomain, Q.core.realLift x = P.core.realLift x
  scale : ∀ x ∈ Q.core.realDomain, Q.scale x = P.scale x
  tree : Q.core.tree = P.core.tree
  value : ∀ x ∈ Q.core.realDomain, Q.value x = P.value x
