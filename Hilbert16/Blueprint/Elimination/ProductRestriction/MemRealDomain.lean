import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems

/-!
# `mem_realDomain`

One declaration of `Hilbert16.Blueprint.Elimination.ProductRestriction`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Elimination Filter
open scoped Topology

namespace Elimination

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

namespace ProductRestriction

theorem mem_realDomain {P Q : RealPacketField Tag F n b} {U : Set (Space n)}
    {W : Set (Space k)} (h : ProductRestriction P Q U W) (x : Space (n + k)) :
    x ∈ Q.core.realDomain ↔
      (fun j => x (Fin.castAdd k j)) ∈ U ∧ (fun j => x (Fin.natAdd n j)) ∈ W := by
  rw [Q.core.real_domain_product x, h.ordinary_eq, h.free_eq]
