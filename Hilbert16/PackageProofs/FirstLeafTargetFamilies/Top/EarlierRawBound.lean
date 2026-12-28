import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChildUpgradeTransport.Identities
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.EarlierRawComparison
/-!
# The earlier raw contribution on a successor collar

The old upgrade supplies the actual raw value and decay. A paid multiplier
on the later geometry leaves half of that same join precision.
Source: 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.ChildUpgradeTransport

/-- A paid multiplier bounds the literal later-family raw child, using
the earlier upgrade's value on the common region and its retained lift. -/
theorem leaf_earlier_successor_weighted_bound {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) {a : ℝ} (Z : EarlierChildUpgrade G a)
    (hp : p.val + 1 < m)
    {R' : PacketRequest m n k b} (T : PacketTest F n b R') (E : PacketEvaluation C T)
    (same : SamePacketPath G.test T) (lifts : E.lift = (G.evaluation ()).lift)
    (target : ℝ) (sign : Bool) (z : ℂ)
    (hz : z ∈ (Z.selected.geometry.room sign p).fringe)
    (above : (Z.selected.geometry.room sign p).good z.re +
      (Z.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (ready : Z.far.threshold.Ready G.test.path z.re)
    (domain : z ∈ E.domain sign (PacketLabel.child p (prefixCoefficients ell p) a))
    (paid : (target - a) * ((T.geometry.determination sign p).scale p z).re ≤
      (Z.precision / 2) * T.path.joinCost p z.re) :
    ‖Complex.exp (((target - a : ℝ) : ℂ) * (T.geometry.determination sign p).scale p z) *
      (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤
      Z.constant * Real.exp (-(Z.precision / 2) * T.path.joinCost p z.re) := by
  have heq := leaf_earlier_successor_raw_eq G Z hp T E same lifts sign z hz above ready domain
  have hbound := Z.bound sign z hz above ready
  rw [← heq, samePacketPath_joinCost_eq G.test T same] at hbound
  let x := ((T.geometry.determination sign p).scale p z).re
  let J := T.path.joinCost p z.re
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  calc
    _ ≤ Real.exp ((target - a) * x) * (Z.constant * Real.exp (-Z.precision * J)) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = Z.constant * Real.exp ((target - a) * x - Z.precision * J) := by
      rw [show (target - a) * x - Z.precision * J =
        (target - a) * x + (-Z.precision * J) by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by dsimp [x, J] at *; linarith)) Z.constant_positive.le

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
