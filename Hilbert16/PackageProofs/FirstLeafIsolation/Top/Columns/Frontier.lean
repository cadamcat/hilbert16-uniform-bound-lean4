import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Columns.Geometry
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
import Hilbert16.PackageProofs.WeightedMaximum.NonnegativeScale
/-!
# The boundary of a coupled-domain cut

Source: 03-separation.tex:270–294,799–817.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.WeightedMaximum
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- The full proxy domain is the union of its two lateral domains. -/
theorem proxy_domain_eq_union (B : CoupledProxyFamily G) (i : ι) :
    B.domain i = coupledDomain (B.narrowing i).geometry true p ∪
      coupledDomain (B.narrowing i).geometry false p := by
  ext z
  constructor
  · rintro ⟨sign, hz⟩
    cases sign
    · exact Or.inr hz
    · exact Or.inl hz
  · rintro (hz | hz)
    · exact ⟨true, hz⟩
    · exact ⟨false, hz⟩

theorem proxy_closure_below_both_outer_sides (B : CoupledProxyFamily G) (i : ι)
    {z : ℂ} (hz : z ∈ closure (B.domain i))
    (hstart : (B.narrowing i).geometry.commonStart < z.re) :
    ∀ sign, signedHeight sign z ≤
      ((B.narrowing i).geometry.room sign p).side z.re := by
  let Q := (B.narrowing i).geometry
  have hclosure : ∃ s : Bool, z ∈ closure (coupledDomain Q s p) := by
    rw [proxy_domain_eq_union B i, closure_union] at hz
    rcases hz with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  rcases hclosure with ⟨s, hzs⟩
  obtain ⟨_, hlower, hside⟩ := closure_coupledDomain_subset Q s p hzs
  have hflip : signedHeight (!s) z = -signedHeight s z := by
    cases s <;> simp [signedHeight, lateralSign]
  have hfirst := Q.first_lower (rootIndex p) rfl s z.re hstart
  have hrootle : rootIndex p ≤ p := by
    change 0 ≤ p.val
    omega
  have hrootgood : (Q.room (!s) (rootIndex p)).good z.re <
      (Q.room (!s) p).side z.re := by
    have hrootstart : (Q.room (!s) (rootIndex p)).start < z.re := by
      rw [Q.common_start]
      exact hstart
    have hrootordered := (Q.room (!s) (rootIndex p)).ordered z.re hrootstart
    have hrootcollar := (Q.room (!s) (rootIndex p)).collar_positive z.re hrootstart
    have hrootsideWidth := (Q.room (!s) (rootIndex p)).side_positive z.re hrootstart
    have hgoodroot : (Q.room (!s) (rootIndex p)).good z.re <
        (Q.room (!s) (rootIndex p)).side z.re := by
      rcases hrootordered with ⟨_, hmiddle, _⟩
      linarith
    exact hgoodroot.trans_le
      ((Hilbert16.PackageProofs.SourceEnvelope.side_height_strictMono Q (!s) hstart).monotone hrootle)
  intro sign
  change signedHeight sign z ≤ (Q.room sign p).side z.re
  by_cases hsign : sign = s
  · subst sign
    exact hside
  · have hsign' : sign = !s := by
      cases s <;> cases sign <;> simp_all
    rw [hsign']
    change signedHeight (!s) z ≤ (Q.room (!s) p).side z.re
    exact le_of_lt (calc
      signedHeight (!s) z = -signedHeight s z := hflip
      _ ≤ -(Q.room s (rootIndex p)).lower z.re := by linarith
      _ ≤ (Q.room (!s) (rootIndex p)).good z.re := hfirst
      _ < (Q.room (!s) p).side z.re := hrootgood)

theorem eventually_proxy_cut_frontier_clean (B : CoupledProxyFamily G) (i : ι) :
    ∃ T : ℝ, ∀ col, T ≤ col → ∀ z ∈ frontier (B.domain i ∩ {w : ℂ | col < w.re}),
      z.re = col ∨ B.x i z = 0 := by
  classical
  let Q := (B.narrowing i).geometry
  refine ⟨Q.commonStart + 1, ?_⟩
  intro col hcol z hz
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

end Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns
