import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.CoupledPackets
import Mathlib.Analysis.Complex.Convex
import Hilbert16.PackageProofs.FiniteChildIsolation.StateFacts
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceEvaluation
/-!
# ContourOrder

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem side_height_strictMono {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) :
    StrictMono (fun j => (geometry.room sign j).side u) := by
  cases m with
  | zero => exact fun i => Fin.elim0 i
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : (geometry.room sign j.castSucc).start < u := by
      rw [geometry.common_start]; exact hu
    have hn : (geometry.room sign j.succ).start < u := by
      rw [geometry.common_start]; exact hu
    have hnest := geometry.contours_nested sign j.castSucc (Nat.succ_lt_succ j.isLt) u hu
    have hside := (geometry.room sign j.castSucc).side_positive u hj
    have hnextside := (geometry.room sign j.succ).side_positive u hn
    have hnextcollar := (geometry.room sign j.succ).collar_positive u hn
    have hnext := ((geometry.room sign j.succ).ordered u hn).2.1
    change (geometry.room sign j.castSucc).side u +
      (geometry.room sign j.castSucc).sideWidth u <
        (geometry.room sign j.succ).good u - (geometry.room sign j.succ).collarWidth u at hnest
    linarith

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
