import Hilbert16.Blueprint.Elimination.Normalization.LeadingNormalization
import Hilbert16.Blueprint.Elimination.Normalization.RetainsAnchors2
import Hilbert16.Blueprint.Elimination.Normalization.TransportWitness
import Hilbert16.Blueprint.Elimination.Normalization.ZeroIff
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems

/-!
# `LeadingNormalization.exists_retained_anchors`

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

/-- Transport `A : PacketRegimeWitness P.core` along `N.flag : SamePacketFlag P N.normalized`
onto a covered tail shift `q ↦ q + N₀`, producing `A' : PacketRegimeWitness N.normalized.core`
with `∀ q, A'.point q = A.point (q + N₀)` and `P.value (A.point (q + N₀)) = 0 ↔ N.normalized.value (A'.point q) = 0`. -/
theorem LeadingNormalization.exists_retained_anchors {P : RealPacketField Tag F n b}
    (N : LeadingNormalization P) (A : PacketRegimeWitness P.core) :
    ∃ (A' : PacketRegimeWitness N.normalized.core) (N₀ : ℕ),
      (∀ q, A'.point q = A.point (q + N₀)) ∧
      (∀ q, P.value (A.point (q + N₀)) = 0 ↔ N.normalized.value (A'.point q) = 0) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (N.retains_anchors A)
  let sub : ℕ → ℕ := fun q => q + N₀
  have hsub : StrictMono sub := fun _ _ h => Nat.add_lt_add_right h N₀
  let A' := N.flag.transportWitness A sub hsub (fun q => hN₀ (q + N₀) (Nat.le_add_left N₀ q))
  exact ⟨A', N₀, fun _ => rfl, fun q => N.zero_iff (A'.admissible q)⟩
