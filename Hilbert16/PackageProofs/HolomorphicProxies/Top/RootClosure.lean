import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
/-!
# Closure of a region between inward first-band sides

Strict continuous side margins and a later left start retain the whole
complex closure inside the original coupled domain.
Source: 03-separation.tex:117–120,413–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The first room contains every nonnegative height below its side. -/
theorem firstBand_mem_coupledDomain_of_nonneg_below_side (geometry : AngularGeometry P)
    {p : Fin m} (hp : p.val = 0) {sign : Bool} {z : ℂ}
    (hstart : geometry.commonStart < z.re) (hheight : 0 ≤ signedHeight sign z)
    (hside : signedHeight sign z < (geometry.room sign p).side z.re) :
    z ∈ coupledDomain geometry sign p := by
  have hu : (geometry.room sign p).start < z.re := by rwa [geometry.common_start]
  have hray := geometry.root_ray p hp sign z.re hu
  have hlower : (geometry.room sign p).lower z.re < 0 := by
    simpa only [BandRoom.domain, mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im,
      signedHeight, mul_zero] using hray.2.1
  have hord := (geometry.room sign p).ordered z.re hu
  have hwidth := (geometry.room sign p).side_positive z.re hu
  rw [firstBand_coupledDomain_eq geometry sign hp]
  exact ⟨⟨hu, hlower.trans_le hheight, by linarith [hord.2.2]⟩, hside⟩

/-- Bounds by the two lateral sides retain membership in the original
full first-band domain, choosing the nonnegative height determination. -/
theorem firstBand_mem_fullCoupledDomain_of_side_bounds (geometry : AngularGeometry P)
    {p : Fin m} (hp : p.val = 0) {z : ℂ} (hstart : geometry.commonStart < z.re)
    (hside : ∀ sign, signedHeight sign z < (geometry.room sign p).side z.re) :
    z ∈ fullCoupledDomain geometry p := by
  by_cases him : 0 ≤ z.im
  · exact ⟨true, firstBand_mem_coupledDomain_of_nonneg_below_side geometry hp hstart
      (by simpa [signedHeight, lateralSign] using him) (hside true)⟩
  · exact ⟨false, firstBand_mem_coupledDomain_of_nonneg_below_side geometry hp hstart
      (by simpa [signedHeight, lateralSign] using (lt_of_not_ge him).le) (hside false)⟩

/-- The weak continuous side bounds also hold on the entire complex closure. -/
theorem closure_side_graph_bounds {s : Set ℂ} {start : ℝ} {side : Bool → ℝ → ℝ}
    (hcontinuous : ∀ sign, Continuous (side sign))
    (hs : ∀ z ∈ s, start ≤ z.re ∧ ∀ sign, signedHeight sign z ≤ side sign z.re) :
    ∀ z ∈ closure s, start ≤ z.re ∧ ∀ sign, signedHeight sign z ≤ side sign z.re := by
  intro z hz
  refine ⟨closure_minimal (fun w hw => (hs w hw).1)
    (isClosed_le continuous_const Complex.continuous_re) hz, ?_⟩
  intro sign
  exact closure_minimal (fun w hw => (hs w hw).2 sign)
    (isClosed_le (show Continuous (signedHeight sign) from
      continuous_const.mul Complex.continuous_im)
      ((hcontinuous sign).comp Complex.continuous_re)) hz

/-- A strict original side margin and a strict left margin retain a
whole closure in the original first-band domain and forward cut. -/
theorem closure_subset_firstBand_forward_cut (geometry : AngularGeometry P)
    {p : Fin m} (hp : p.val = 0) {s : Set ℂ} {start cut : ℝ}
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign))
    (hstart : geometry.commonStart < start) (hcut : cut < start)
    (hmargin : ∀ sign u, start ≤ u → side sign u < (geometry.room sign p).side u)
    (hs : ∀ z ∈ s, start ≤ z.re ∧ ∀ sign, signedHeight sign z ≤ side sign z.re) :
    closure s ⊆ fullCoupledDomain geometry p ∩ {z : ℂ | cut < z.re} := by
  intro z hz
  obtain ⟨hre, hheight⟩ := closure_side_graph_bounds hcontinuous hs z hz
  exact ⟨firstBand_mem_fullCoupledDomain_of_side_bounds geometry hp (hstart.trans_le hre)
    (fun sign => (hheight sign).trans_lt (hmargin sign z.re hre)), hcut.trans_le hre⟩

end Hilbert16.PackageProofs.HolomorphicProxies
