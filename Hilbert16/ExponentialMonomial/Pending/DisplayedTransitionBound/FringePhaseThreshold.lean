import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Common thresholds for the owning fringe phase -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceAlgebra

/-- Increasing only the requested logarithm comparisons makes the owning
phase exceed any fixed real constant, uniformly over the family. -/
theorem owningFringe_phase_ge_uniform
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b Q ι) (L : ℝ) :
    ∃ H : RateThreshold m,
      CommonFar A H ∧
      ∀ (idx : ι) (sign : Bool) (j : Fin m) (z : ℂ),
        z ∈ ((A.test idx).geometry.room sign j).fringe →
        H.Ready (A.test idx).path z.re →
        L ≤ (((A.test idx).geometry.determination sign j).scale j z).re := by
  let T := max L (5040 * A.commonBound)
  let H : RateThreshold m := ⟨(List.finRange m).map fun j => (.logarithm j, T)⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    exact Or.inl ⟨j, rfl⟩
  · intro idx sign j z hz hr
    have hT : T ≤ (A.test idx).path.referenceLog j z.re :=
      hr (.logarithm j, T) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    have hpay : 5040 * A.commonBound * (1 : ℝ) ≤
        (1 : ℝ) * (A.test idx).path.referenceLog j z.re := by
      simpa using (le_max_right L (5040 * A.commonBound)).trans hT
    have hphase := belowSide_reference_loss_le (A.test idx).geometry
      (BandRoom.fringe_subset_belowSide _ hz) (A.geometry_bound idx) (by norm_num : (0 : ℝ) ≤ 1) hpay
    simpa using ((le_max_left L (5040 * A.commonBound)).trans hT).trans
      (by simpa using hphase)

end Hilbert16.ExponentialMonomial
