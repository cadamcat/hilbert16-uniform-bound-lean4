import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DefiningExtension
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.RootClipping
import Hilbert16.PackageProofs.HolomorphicProxies.Top.RootClosure
/-!
# The full domain between corrected first-band sides

The clipped lateral rooms together give exactly the region between the
two continuous inward sides. Its whole closure remains in the old domain,
and positivity excludes boundary zeros away from the two owning fringes.
Source: 03-separation.tex:117–120,413–433.
-/

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The region between two continuous side graphs is open. -/
theorem isOpen_inward_graph (start : ℝ) (side : Bool → ℝ → ℝ)
    (hcontinuous : ∀ sign, Continuous (side sign)) :
    IsOpen {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} := by
  have hsides : IsOpen {z : ℂ | ∀ sign, signedHeight sign z < side sign z.re} := by
    have heq : {z : ℂ | ∀ sign, signedHeight sign z < side sign z.re} =
        ⋂ sign : Bool, {z : ℂ | signedHeight sign z < side sign z.re} := by
      ext z
      simp only [mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact isOpen_iInter_of_finite fun sign => isOpen_lt
      (show Continuous (signedHeight sign) from continuous_const.mul Complex.continuous_im)
      ((hcontinuous sign).comp Complex.continuous_re)
  exact (isOpen_lt continuous_const Complex.continuous_re).inter hsides

/-- Clipping excludes the opposite old good contour, so both lateral
determinations have the same region between the installed inward sides. -/
theorem firstBand_fullCoupledDomain_eq_inward_graph (geometry : AngularGeometry P)
    {p : Fin m} (hp : p.val = 0) {start : ℝ}
    (hstart : geometry.commonStart ≤ start) (side : Bool → ℝ → ℝ)
    (hside : ∀ sign u, start < u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    (N : AngularNarrowing geometry p) (hNstart : N.geometry.commonStart = start)
    (hNside : ∀ sign, (N.geometry.room sign p).side = side sign)
    (hrooms : ∀ sign, (N.geometry.room sign p).domain ⊆
      (rootClippedRoom geometry sign p).domain ∩ {z : ℂ | start < z.re}) :
    fullCoupledDomain N.geometry p =
      {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} := by
  ext z
  constructor
  · rintro ⟨sign, hz⟩
    obtain ⟨hroom, hbelow⟩ := (firstBand_coupledDomain_eq N.geometry sign hp).subset hz
    obtain ⟨hclipped, hlate⟩ := hrooms sign hroom
    rw [hNside sign] at hbelow
    exact mem_side_graph_of_firstBand_clippedRoom_below geometry hp hstart side hside
      hclipped hlate hbelow
  · intro hz
    apply firstBand_mem_fullCoupledDomain_of_side_bounds N.geometry hp
    · simpa only [hNstart] using hz.1
    · intro sign
      rw [hNside sign]
      exact hz.2 sign

/-- Every zero on the entire closed inward region belongs to an original
owning fringe: strict inequalities at both sides would force positivity,
even on the left boundary. -/
theorem inward_graph_closure_zero_mem_firstBand_fringe (geometry : AngularGeometry P)
    {p : Fin m} (hp : p.val = 0) {start : ℝ}
    (hstart : geometry.commonStart < start) (side : Bool → ℝ → ℝ)
    (hcontinuous : ∀ sign, Continuous (side sign))
    (hside : ∀ sign u, start ≤ u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    (barrier : ℂ → ℂ)
    (hpositive : ∀ z : ℂ, start ≤ z.re →
      (∀ sign, signedHeight sign z < side sign z.re) → 0 < (barrier z).re)
    {z : ℂ}
    (hz : z ∈ closure {w : ℂ | start < w.re ∧ ∀ sign, signedHeight sign w < side sign w.re})
    (hzero : (barrier z).re = 0) :
    ∃ sign, z ∈ coupledDomain geometry sign p ∧ z ∈ (geometry.room sign p).fringe := by
  classical
  obtain ⟨hre, hheights⟩ := closure_side_graph_bounds hcontinuous
    (fun w hw => ⟨hw.1.le, fun sign => (hw.2 sign).le⟩) z hz
  have hequal : ∃ sign, signedHeight sign z = side sign z.re := by
    by_contra! hne
    have hpos := hpositive z hre (fun sign => lt_of_le_of_ne (hheights sign) (hne sign))
    linarith
  obtain ⟨sign, hequal⟩ := hequal
  have hmargin := hside sign z.re hre
  have hu : (geometry.room sign p).start < z.re := by
    rw [geometry.common_start]
    exact hstart.trans_le hre
  have hgood := ((geometry.room sign p).collar_small z.re hu).1
  have hheight : 0 ≤ signedHeight sign z := by
    rw [hequal]
    exact (hgood.trans hmargin.1).le
  have hbelow : signedHeight sign z < (geometry.room sign p).side z.re := by
    simpa only [hequal] using hmargin.2
  have hcoupled := firstBand_mem_coupledDomain_of_nonneg_below_side geometry hp
    (hstart.trans_le hre) hheight hbelow
  refine ⟨sign, hcoupled,
    ((firstBand_coupledDomain_eq geometry sign hp).subset hcoupled).1, ?_, hbelow.le⟩
  rw [hequal]
  have hwidth := (geometry.room sign p).collar_positive z.re hu
  linarith [hmargin.1]

end Hilbert16.PackageProofs.HolomorphicProxies
