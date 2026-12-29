import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.CoupledPackets
import Mathlib.Analysis.Complex.Convex
import Hilbert16.PackageProofs.FiniteChildIsolation.StateFacts
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceEvaluation
/-!
# ExponentialDifference

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem norm_exp_sub_exp_le_of_re_le {x y : ℂ} {R : ℝ}
    (hx : x.re ≤ R) (hy : y.re ≤ R) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp R * ‖x - y‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := {z : ℂ | z.re ≤ R})
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by simpa only [Complex.norm_exp] using Real.exp_le_exp.mpr hz)
    (convex_halfSpace_re_le R) hy hx

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
