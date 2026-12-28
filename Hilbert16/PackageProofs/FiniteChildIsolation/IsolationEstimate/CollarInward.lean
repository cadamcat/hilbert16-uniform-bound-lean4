import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ContourOrder
/-!
# CollarInward

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem norm_le_exp_of_logPlusNorm_le {x : ℂ} {L : ℝ} (h : logPlusNorm x ≤ L) : ‖x‖ ≤ Real.exp L := by
  have hpos : 0 < max (1 : ℝ) ‖x‖ := zero_lt_one.trans_le (le_max_left _ _)
  calc
    ‖x‖ ≤ max 1 ‖x‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖x‖)) := (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr h

theorem collar_inward_next {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} (hj : j.val + 1 < m)
    {z : ℂ} (hz : z ∈ (geometry.room sign j).collar) :
    z ∈ (geometry.room sign ⟨j.val + 1, hj⟩).domain ∧
      signedHeight sign z < (geometry.room sign j).side z.re ∧
      signedHeight sign z < (geometry.room sign ⟨j.val + 1, hj⟩).side z.re := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  have hside := (geometry.room sign j).side_positive z.re hz.1.1
  have horder := ((geometry.room sign j).ordered z.re hz.1.1).2.1
  have hown : signedHeight sign z < (geometry.room sign j).side z.re := by linarith
  have hfringe : z ∈ (geometry.room sign j).fringe := ⟨hz.1, by linarith, hown.le⟩
  have hstart : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1.1
  exact ⟨geometry.fringe_overlap sign j hj hfringe, hown,
    hown.trans (side_height_strictMono geometry sign hstart (by change j.val < j.val + 1; omega))⟩

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
