import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Columns.Frontier
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Columns.Geometry
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
import Hilbert16.PackageProofs.WeightedMaximum.NonnegativeScale
/-!
# All cut frontiers past the narrowed common start

Source: 03-separation.tex:321–433,807–848.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

open Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns
open Hilbert16.PackageProofs.WeightedMaximum

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

theorem proxy_cut_frontier_of_commonStart_le (B : CoupledProxyFamily G) (i : ι)
    {col : ℝ} (hcol : (B.narrowing i).geometry.commonStart ≤ col)
    {z : ℂ} (hz : z ∈ frontier (B.domain i ∩ {w : ℂ | col < w.re})) :
    z.re = col ∨ B.x i z = 0 := by
  classical
  let Q := (B.narrowing i).geometry
  by_cases hcolz : z.re = col
  · exact Or.inl hcolz
  · right
    have hzcutcl : z ∈ closure (B.domain i ∩ {w : ℂ | col < w.re}) :=
      frontier_subset_closure hz
    have hcol_lt : col < z.re :=
      lt_of_le_of_ne (left_le_re_of_mem_proxy_cut_closure B hzcutcl) (Ne.symm hcolz)
    have hstart : Q.commonStart < z.re := by linarith
    have hzfront : z ∈ frontier (B.domain i) :=
      mem_proxy_frontier_of_mem_cut_frontier B hz hcolz
    have hzcl : z ∈ closure (B.domain i) := frontier_subset_closure hzfront
    have hznot : z ∉ B.domain i := by
      have hopen : IsOpen (B.domain i) := B.domain_open i
      simpa only [frontier, hopen.interior_eq, Set.mem_sdiff] using hzfront |>.2
    have hsideBounds := proxy_closure_below_both_outer_sides B i hzcl hstart
    have hsomeSide : ∃ sign, ¬ signedHeight sign z < (Q.room sign p).side z.re := by
      by_contra! hstrict
      apply hznot
      by_cases him : 0 ≤ z.im
      · exact ⟨true, mem_coupledDomain_of_nonneg_below_outer_side Q true p hstart
          (by simpa [signedHeight, lateralSign] using him) (hstrict true)⟩
      · exact ⟨false, mem_coupledDomain_of_nonneg_below_outer_side Q false p hstart
          (by simpa [signedHeight, lateralSign] using neg_nonneg.mpr (lt_of_not_ge him).le)
          (hstrict false)⟩
    obtain ⟨sign, hnotlt⟩ := hsomeSide
    have hside : signedHeight sign z = (Q.room sign p).side z.re :=
      le_antisymm (hsideBounds sign) (le_of_not_gt hnotlt)
    have hsidecl' := atHeight_mem_closure_coupledDomain Q sign p hstart
      (lower_root_lt_side Q sign p hstart).le le_rfl
    have hat : atHeight sign z.re ((Q.room sign p).side z.re) = z := by
      rw [← hside]
      exact atHeight_signedHeight sign z
    have hsidecl : z ∈ closure (coupledDomain Q sign p) := by
      rw [← hat]
      exact hsidecl'
    have hdef := B.side_defining i sign z hsidecl
    change Q.sideDefining sign p z = B.barrier i z at hdef
    have hzero := Q.side_equation sign p z.re
      (by rw [Q.common_start]; exact hstart)
    rw [hat] at hzero
    change (B.barrier i z).re = 0
    rw [← hdef]
    exact hzero


end Hilbert16.PackageProofs.ZeroRootTargetFamilies
