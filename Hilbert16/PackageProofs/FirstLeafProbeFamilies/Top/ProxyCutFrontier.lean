import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyDomainCover
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyDomainGeometry
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
import Hilbert16.PackageProofs.WeightedMaximum.NonnegativeScale
/-!
# The actual frontier of a forward proxy cut

After the narrowed common start a frontier point off the cut is on
one of the two outer sides. The exact side identity makes its barrier
height zero, including both lateral determinations.
Source: 03-separation.tex:321–433,825–848,888–898.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.WeightedMaximum
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every outer side has exactly zero proxy barrier height. -/
theorem probe_proxy_side_zero (B : CoupledProxyFamily G) (i : ι) (sign : Bool)
    {u : ℝ} (hu : (B.narrowing i).geometry.commonStart < u) :
    B.x i (atHeight sign u (((B.narrowing i).geometry.room sign p).side u)) = 0 := by
  have hcl := probe_side_mem_coupled_closure (B.narrowing i).geometry sign p hu
  have hroom : ((B.narrowing i).geometry.room sign p).start < u := by
    rwa [(B.narrowing i).geometry.common_start]
  unfold CoupledProxyFamily.x CoupledProxyFamily.barrier
  rw [← B.side_defining i sign _ hcl]
  exact (B.narrowing i).geometry.side_equation sign p u hroom

/-- The narrowed domain has no additional cut frontier beyond its start. -/
theorem probe_proxy_cut_frontier (B : CoupledProxyFamily G) (i : ι) (left : ℝ)
    (hstart : (B.narrowing i).geometry.commonStart ≤ left) :
    ∀ z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re}),
      z.re = left ∨ B.x i z = 0 := by
  intro z hz
  by_cases hre : z.re = left
  · exact Or.inl hre
  · right
    let Q := (B.narrowing i).geometry
    have hleft : left < z.re := lt_of_le_of_ne
      (left_le_re_of_mem_proxy_cut_closure B (frontier_subset_closure hz)) (Ne.symm hre)
    have hlate : Q.commonStart < z.re := hstart.trans_lt hleft
    have hfront := mem_proxy_frontier_of_mem_cut_frontier B hz hre
    have hnot : z ∉ B.domain i := by
      have hopen : IsOpen (B.domain i) := B.domain_open i
      simpa only [frontier, hopen.interior_eq, mem_sdiff] using hfront.2
    have hsides : ∀ sign, signedHeight sign z ≤ (Q.room sign p).side z.re := by
      intro sign
      have hh : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
      have hs : Continuous (fun w : ℂ => (Q.room sign p).side w.re) :=
        (Q.room sign p).continuous_side.comp Complex.continuous_re
      exact closure_minimal (fun w hw => (probe_full_coupled_side_bounds Q p hw sign).le)
        (isClosed_le hh hs) hfront.1
    have hex : ∃ sign, ¬ signedHeight sign z < (Q.room sign p).side z.re := by
      by_contra! hall
      apply hnot
      by_cases him : 0 ≤ z.im
      · exact ⟨true, probe_mem_coupled_of_nonnegative_side Q true p hlate
          (by simpa [signedHeight, lateralSign] using him) (hall true)⟩
      · exact ⟨false, probe_mem_coupled_of_nonnegative_side Q false p hlate
          (by simpa [signedHeight, lateralSign] using neg_nonneg.mpr (lt_of_not_ge him).le)
          (hall false)⟩
    obtain ⟨sign, hsign⟩ := hex
    have heq : signedHeight sign z = (Q.room sign p).side z.re :=
      le_antisymm (hsides sign) (le_of_not_gt hsign)
    have hat : atHeight sign z.re ((Q.room sign p).side z.re) = z := by
      rw [← heq]
      exact atHeight_signedHeight sign z
    rw [← hat]
    exact probe_proxy_side_zero B i sign hlate

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
