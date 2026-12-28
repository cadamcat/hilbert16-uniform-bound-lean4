import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Tails of target sequences

The tail `q ↦ q + N` of an actual target sequence is an actual target sequence of the same
request, with the same points and lifts.
Source: 03-separation.tex:228–235,1288–1299.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The tail of a target sequence from index `N`.
Source: 03-separation.tex:228–235,1288–1299. -/
theorem exists_shifted_targets {R : PacketRequest m n k b} (T : PacketTargets C R) (N : ℕ) :
    ∃ T' : PacketTargets C R, (∀ q, T'.point q = T.point (q + N)) ∧
      (∀ q, T'.lift q = T.lift (q + N)) := by
  have hmono : StrictMono (fun q : ℕ => q + N) := fun _ _ h => Nat.add_lt_add_right h N
  refine ⟨⟨T.firstBand, T.firstBand_zero, fun q => T.point (q + N),
    fun q => T.point_admissible (q + N), fun q => T.lift (q + N),
    fun q => T.lift_real (q + N), fun q => T.central (q + N),
    fun q i => T.logarithm (q + N) i, fun q i => T.background (q + N) i,
    fun q i => T.logarithm_real (q + N) i, fun q i => T.background_real (q + N) i,
    fun q => T.ordinary_range (q + N), T.flag.reindex (fun q => q + N) hmono,
    T.flag_saturated.reindex (fun q => q + N) hmono,
    fun q i => T.flag_scale (q + N) i, fun q i => T.flag_background (q + N) i⟩,
    fun q => rfl, fun q => rfl⟩

end Hilbert16.Separation
