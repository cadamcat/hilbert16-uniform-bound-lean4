import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray

/-!
# `PositivePacketPlan`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Positive`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- A finite positive calculation stays inside a compact ordinary
representative room and explicitly requests both sides of each zero-prefix
comparison. Source: 04-calculus.tex:46–77,569–586. -/
structure PositivePacketPlan (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (limit : ComplexSpace n → ℂ) (domain : Set (ComplexSpace n))
    extends PlannedPacketRequest C R where
  ordinary_compact : IsCompact (closure working.ordinary.larger)
  ordinary_inside : closure working.ordinary.larger ⊆ domain
  coefficient_domains : ∀ sign, working.ordinary.larger ⊆ (C.coefficient sign 0).domain
  coefficient_values : ∀ sign x, x ∈ working.ordinary.larger →
    (C.coefficient sign 0).value x = limit x
  zero_labels : ∀ sign (j : Fin m), (sign, ⟨j.castSucc, 0⟩) ∈ working.labels
  next_domains : ∀ sign (j : Fin m) (h : j.val + 1 < m),
    ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
      backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ working.domainUses
