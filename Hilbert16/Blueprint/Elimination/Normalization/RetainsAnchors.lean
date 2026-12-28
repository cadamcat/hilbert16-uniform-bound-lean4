import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems

/-!
# `SamePacketFlag.retains_anchors`

One declaration of `Hilbert16.Blueprint.Elimination.Normalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Any field sharing the packet flag of `P` eventually contains any regime
witness of `P`, since `Q.core.ordinaryDomain` is an open neighborhood of `b`
and `Q.core.freeDomain = P.core.freeDomain`. -/
theorem SamePacketFlag.retains_anchors {P Q : RealPacketField Tag F n b}
    (hflag : SamePacketFlag P Q) (A : PacketRegimeWitness P.core) :
    ∀ᶠ q in atTop, A.point q ∈ Q.core.realDomain := by
  have ht : ∀ᶠ q in atTop,
      (fun j => A.point q (Fin.castAdd k j)) ∈ Q.core.ordinaryDomain :=
    A.ordinary_converges.eventually
      (Q.core.ordinaryDomain_open.mem_nhds Q.core.ordinary_contains)
  filter_upwards [ht] with q hq
  apply (Q.core.real_domain_product _).mpr
  refine ⟨hq, ?_⟩
  rw [hflag.free_eq]
  exact ((P.core.real_domain_product _).mp (A.admissible q)).2
