import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.SourceRatios.ProxyPhaseStrip
/-!
# Comparison through retained raw-rate interpolation

The actual convex interpolation preserves a common band error through every
collar endpoint. The free retained scale therefore adds only the absolute
proxy correction to its original exponential.
Source: 03-separation.tex:321–433,959–1001.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WideRectangleUpgrade

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.SourceEnvelope
open Hilbert16.PackageProofs.SourceRatios
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A real convex interpolation preserves one absolute error bound. -/
theorem norm_affine_interpolation_sub_le {a b t : ℂ} {θ M : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (ha : ‖a - t‖ ≤ M) (hb : ‖b - t‖ ≤ M) :
    ‖(1 - (θ : ℂ)) * a + (θ : ℂ) * b - t‖ ≤ M := by
  have heq : (1 - (θ : ℂ)) * a + (θ : ℂ) * b - t =
      (1 - (θ : ℂ)) * (a - t) + (θ : ℂ) * (b - t) := by ring
  have hleft : ‖1 - (θ : ℂ)‖ = 1 - θ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  rw [heq]
  calc
    _ ≤ ‖(1 - (θ : ℂ)) * (a - t)‖ + ‖(θ : ℂ) * (b - t)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖a - t‖ + θ * ‖b - t‖ := by
      rw [norm_mul, norm_mul, hleft, Complex.norm_of_nonneg hθ.1]
    _ ≤ (1 - θ) * M + θ * M := add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left hb hθ.1)
    _ = M := by ring

/-- Every actual retained raw rate inherits a common comparison bound
from its original bands at the same point, including collar endpoints. -/
theorem norm_rawRate_sub_le_of_band_bounds (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z t : ℂ} {M : ℝ} (hpr : p ≤ r) (hz : z ∈ B.domain i)
    (hband : ∀ (sign : Bool) (j : Fin m), j ≤ p →
      z ∈ ((A.test i).geometry.room sign j).domain →
      ‖((A.test i).geometry.determination sign j).scale r z - t‖ ≤ M) :
    ‖B.rawRate i r z - t‖ ≤ M := by
  obtain ⟨sign, hsign⟩ := hz
  have hold := (B.narrowing i).coupled_subset sign hsign
  rw [B.rate_on i sign r hpr hsign]
  rcases (G.packet i sign).cover z hold with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [((G.packet i sign).closed_rate_local j hjp r z hpr hpiece hold).eq_of_nhds]
    exact hband sign j hjp hpiece.1
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    have hnextp : (⟨j.val + 1, hjnext⟩ : Fin m) ≤ p := Nat.succ_le_of_lt hj
    obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    rw [(G.packet i sign).rate_interpolation j hj r z hpr hcollar hold, ← heq]
    exact norm_affine_interpolation_sub_le hθ (hband sign j hj.le hcollar.1)
      (hband sign ⟨j.val + 1, hjnext⟩ hnextp hnext)

/-- The actual proxy adds its absolute correction only after the
original raw interpolation has preserved the comparison bound. -/
theorem norm_proxy_scale_sub_le_of_band_bounds (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z t : ℂ} {M : ℝ} (hpr : p ≤ r) (hz : z ∈ B.domain i)
    (hband : ∀ (sign : Bool) (j : Fin m), j ≤ p →
      z ∈ ((A.test i).geometry.room sign j).domain →
      ‖((A.test i).geometry.determination sign j).scale r z - t‖ ≤ M) :
    ‖B.scale i r z - t‖ ≤ M + B.error.value z.re := by
  have hraw := norm_rawRate_sub_le_of_band_bounds B hpr hz hband
  have h := (norm_sub_le_norm_sub_add_norm_sub (B.scale i r z) (B.rawRate i r z) t).trans
    (add_le_add (B.scale_approximation i r z hpr hz) hraw)
  exact h.trans_eq (add_comm _ _)

/-- An arbitrary actual retained free-scale proxy differs from the SAME
original free exponential only by its supplied absolute correction error. -/
theorem norm_proxy_free_scale_sub_free_exp (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) {i : ι} (t : Fin k) (hindex : p ≤ F.freeNode t)
    {z : ℂ} (hz : z ∈ B.domain i) :
    ‖B.scale i (F.freeNode t) z - Complex.exp ((A.test i).path.freeLog z t)‖ ≤
      B.error.value z.re := by
  have h := norm_proxy_scale_sub_le_of_band_bounds B hindex hz
    (t := Complex.exp ((A.test i).path.freeLog z t)) (M := 0) (by
      intro sign j _ hband
      rw [BandDetermination.scale,
        ((A.test i).geometry.determination sign j).free_identity z
          ((A.test i).geometry.domain_inside sign j hband) t]
      simp only [sub_self, norm_zero, le_refl])
  simpa only [zero_add] using h

end Hilbert16.PackageProofs.WideRectangleUpgrade
