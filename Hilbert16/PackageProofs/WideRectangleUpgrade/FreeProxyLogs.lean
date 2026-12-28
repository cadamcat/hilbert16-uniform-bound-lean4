import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WideRectangleUpgrade.DependentLogTaylor
/-!
# Free logarithms in the actual proxy domain

Every original band uses the same free path. Convex interpolation and
vertical continuity preserve that identity through all collar endpoints,
so the corrected free logarithm adds only its absolute proxy error.
Source: 03-separation.tex:321–433,959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every actual full proxy domain is contained in its original free path. -/
theorem proxy_domain_subset_path (B : CoupledProxyFamily G) (i : ι) :
    B.domain i ⊆ (A.test i).path.domain := by
  rintro z ⟨sign, hz⟩
  obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hz
  exact (A.test i).geometry.path_domain sign j hband

/-- Each retained or preceding free coordinate keeps its original free
path with only the supplied absolute proxy error, through all endpoints. -/
theorem norm_proxy_free_logarithm_sub_freePath (B : CoupledProxyFamily G)
    {i : ι} (t : Fin k) (hindex : p ≤ F.freeNode t ∨ (F.freeNode t).val + 1 = p.val)
    {z : ℂ} (hz : z ∈ B.domain i) :
    ‖B.logarithm i (F.freeNode t) z - (A.test i).path.freeLog z t‖ ≤ B.error.value z.re := by
  have hfree : ContinuousOn (fun w => (A.test i).path.freeLog w t) (B.domain i) :=
    ((continuous_apply t).comp_continuousOn
      (A.test i).path.freeLog_analytic.continuousOn).mono (proxy_domain_subset_path B i)
  have h := norm_proxy_logarithm_sub_le_of_band_bounds B hindex (B.domain_open i)
    (U := B.domain i) subset_rfl (target := fun w => (A.test i).path.freeLog w t)
    (bound := fun _ => 0) hfree continuousOn_const hz (by
      intro w _ _ sign j _ hband
      rw [((A.test i).geometry.determination sign j).free_identity w
        ((A.test i).geometry.domain_inside sign j hband) t]
      simp only [sub_self, norm_zero, le_refl])
  simpa only [zero_add] using h

end Hilbert16.PackageProofs.WideRectangleUpgrade
