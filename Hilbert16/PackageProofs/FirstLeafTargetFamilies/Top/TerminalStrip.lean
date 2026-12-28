import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
/-!
# A common strip for actual coupled domains

The angular width and the lower real rate bound give a finite strip
controlled by the same geometry constant.
Source: 02-flags.tex:581–634; 03-separation.tex:435–475,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m k : ℕ} {F : FlagSignature m k}

theorem leaf_coupled_domain_im_bound {P : FreePath F} (geom : AngularGeometry P)
    (sign : Bool) (p : Fin m) {z : ℂ} (hz : z ∈ coupledDomain geom sign p) :
    |z.im| ≤ geom.constant ^ 2 := by
  obtain ⟨j, _, hroom, _⟩ := hz
  have hwidth := geom.angular_width sign j z hroom
  have hrate : 1 / geom.constant ≤ P.rate j z.re := by
    have href := geom.reference_positive sign j j z.re hroom.1
    exact (div_le_div_of_nonneg_right (by linarith)
      geom.constant_positive.le).trans (geom.real_rate_bounds sign j j z.re hroom.1).1
  apply hwidth.trans
  calc
    geom.constant / P.rate j z.re ≤ geom.constant / (1 / geom.constant) :=
      div_le_div_of_nonneg_left geom.constant_positive.le
        (div_pos one_pos geom.constant_positive) hrate
    _ = geom.constant ^ 2 := by field_simp

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
