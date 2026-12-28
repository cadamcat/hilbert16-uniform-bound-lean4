import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.PointCutoffLog
import Hilbert16.PackageProofs.SourceRatios.RawTaylorInduction
/-!
# Unit height for supported band points

Source: 03-separation.tex:574–632,700–712.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A source point after the common start has unit height once its real part
exceeds the logarithm of the common constant. -/
theorem abs_im_le_one_of_band {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hu : Real.log A.commonBound ≤ z.re) : |z.im| ≤ 1 := by
  have hw := (A.test i).geometry.angular_width sign j z hz
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hrate := path_rate_ge_exp_of_common_start (A.test i).geometry j hstart
  have hC := A.geometry_bound i
  have hpos := Real.exp_pos z.re
  have h1 : Real.exp (Real.log A.commonBound) ≤ Real.exp z.re := Real.exp_le_exp.mpr hu
  rw [Real.exp_log A.commonBound_positive] at h1
  have hΛ : 0 < (A.test i).path.rate j z.re := hpos.trans_le hrate
  calc |z.im| ≤ (A.test i).geometry.constant / (A.test i).path.rate j z.re := hw
    _ ≤ A.commonBound / (A.test i).path.rate j z.re := div_le_div_of_nonneg_right hC hΛ.le
    _ ≤ 1 := by rw [div_le_one hΛ]; linarith


end Hilbert16.PackageProofs.SourceRatios
