import Mathlib.Data.Finset.Max
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterPacket
import Hilbert16.Separation.SourceGeometry
/-!
Actual vertical admission in coupled domains and the holomorphic logarithm
at the preceding index. The bands fill each interval from the real ray
to its outer side, and the existing preceding proxy retains its original
pure-piece approximation and real-ray normalization.
Source: §3, lines 321–433 and 959–981.
-/

open Set Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- All nonnegative signed heights below the outer good contour belong
to the actual coupled domain, even across every inner collar. -/
theorem mem_coupledDomain_of_nonneg_height_lt_good (geometry : AngularGeometry P)
    {sign : Bool} {p : Fin m} {z : ℂ} (hstart : geometry.commonStart < z.re)
    (hheight : 0 ≤ signedHeight sign z)
    (hgood : signedHeight sign z < (geometry.room sign p).good z.re) :
    z ∈ coupledDomain geometry sign p := by
  classical
  let S := Finset.univ.filter (fun j : Fin m => signedHeight sign z < (geometry.room sign j).good z.re)
  have hp : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩
  have hS : S.Nonempty := ⟨p, hp⟩
  let j := S.min' hS
  have hjp : j ≤ p := Finset.min'_le S p hp
  have hjgood : signedHeight sign z < (geometry.room sign j).good z.re :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hroom (l : Fin m) : (geometry.room sign l).start < z.re := by
    rwa [geometry.common_start]
  have hlower : (geometry.room sign j).lower z.re < signedHeight sign z := by
    by_cases hjzero : j.val = 0
    · have hroot := geometry.root_ray j hjzero sign z.re (hroom j)
      have hnegative : (geometry.room sign j).lower z.re < 0 := by
        simpa only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero] using hroot.2.1
      exact hnegative.trans_le hheight
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hjzero
      let previous : Fin m := ⟨j.val - 1, by omega⟩
      have hprevious : previous < j := by change j.val - 1 < j.val; omega
      have hnot : ¬ signedHeight sign z < (geometry.room sign previous).good z.re := by
        intro h
        exact (not_le_of_gt hprevious) (Finset.min'_le S previous
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hc := (geometry.room sign previous).collar_positive z.re (hroom previous)
      rw [geometry.entering_boundary sign j hjpos z.re hstart]
      change (geometry.room sign previous).good z.re -
        (geometry.room sign previous).collarWidth z.re < signedHeight sign z
      linarith only [le_of_not_gt hnot, hc]
  have horder := (geometry.room sign j).ordered z.re (hroom j)
  have hc := (geometry.room sign j).collar_positive z.re (hroom j)
  have hs := (geometry.room sign j).side_positive z.re (hroom j)
  refine ⟨j, hjp, ⟨hroom j, hlower, by linarith only [hjgood, horder.2.1, horder.2.2, hc, hs]⟩, ?_⟩
  split_ifs with hj
  · linarith only [hjgood, hc]
  · have heq : j = p := le_antisymm hjp (le_of_not_gt hj)
    rw [← heq]
    linarith only [hjgood, horder.2.1, hc, hs]

/-- The actual coupled domain contains the whole nonnegative vertical
interval below its outer side, beyond the outer good contour as well. -/
theorem mem_coupledDomain_of_nonneg_height_lt_side (geometry : AngularGeometry P)
    {sign : Bool} {p : Fin m} {z : ℂ} (hstart : geometry.commonStart < z.re)
    (hheight : 0 ≤ signedHeight sign z)
    (hside : signedHeight sign z < (geometry.room sign p).side z.re) :
    z ∈ coupledDomain geometry sign p := by
  by_cases hgood : signedHeight sign z < (geometry.room sign p).good z.re
  · exact mem_coupledDomain_of_nonneg_height_lt_good geometry hstart hheight hgood
  · have hroom : (geometry.room sign p).start < z.re := by rwa [geometry.common_start]
    have horder := (geometry.room sign p).ordered z.re hroom
    have hc := (geometry.room sign p).collar_positive z.re hroom
    have hs := (geometry.room sign p).side_positive z.re hroom
    refine ⟨p, le_rfl, ⟨hroom, ?_, by linarith only [hside, horder.2.2, hs]⟩, ?_⟩
    · linarith only [le_of_not_gt hgood, horder.1, hc]
    · simpa only [lt_self_iff_false, ite_false] using hside

/-- The open strip bounded by the two actual outer sides. -/
def outerSideStrip (geometry : AngularGeometry P) (p : Fin m) : Set ℂ :=
  {z | geometry.commonStart < z.re ∧
    -(geometry.room false p).side z.re < z.im ∧ z.im < (geometry.room true p).side z.re}

/-- Actual side continuity makes their full intermediate strip open. -/
theorem isOpen_outerSideStrip (geometry : AngularGeometry P) (p : Fin m) :
    IsOpen (outerSideStrip geometry p) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (((geometry.room false p).continuous_side.comp Complex.continuous_re).neg)
      Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im ((geometry.room true p).continuous_side.comp Complex.continuous_re)))

/-- The strip between the actual sides is admitted in the full coupled
union, with the physical sign choosing a lateral determination. -/
theorem outerSideStrip_subset_fullCoupledDomain (geometry : AngularGeometry P) (p : Fin m) :
    outerSideStrip geometry p ⊆ fullCoupledDomain geometry p := by
  intro z hz
  by_cases him : 0 ≤ z.im
  · refine ⟨true, mem_coupledDomain_of_nonneg_height_lt_side geometry hz.1 ?_ ?_⟩
    · simpa [signedHeight, lateralSign] using him
    · simpa [signedHeight, lateralSign] using hz.2.2
  · refine ⟨false, mem_coupledDomain_of_nonneg_height_lt_side geometry hz.1 ?_ ?_⟩
    · simpa [signedHeight, lateralSign] using (neg_nonneg.mpr (lt_of_not_ge him).le)
    · simpa [signedHeight, lateralSign] using (neg_lt_iff_pos_add.mpr (by linarith only [hz.2.1]))

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- Every inward vertical segment on its physical side is admitted in
the actual narrowed proxy domain, including its real endpoint. -/
theorem proxy_vertical_segment_mem_domain (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    {v : ℝ} (hv : v ∈ Icc 0 (signedHeight sign z)) :
    atHeight sign z.re v ∈ B.domain i := by
  have hside := coupledDomain_below_outer_side (B.narrowing i).geometry hz
  obtain ⟨j, _, hband, _⟩ := hz
  have hstart : (B.narrowing i).geometry.commonStart < z.re := by
    simpa only [(B.narrowing i).geometry.common_start] using hband.1
  refine ⟨sign, mem_coupledDomain_of_nonneg_height_lt_side (B.narrowing i).geometry
    (by simpa only [atHeight_re] using hstart) ?_ ?_⟩
  · simpa only [signedHeight_atHeight] using hv.1
  · simpa only [signedHeight_atHeight, atHeight_re] using hv.2.trans_lt hside

/-- The existing actual preceding logarithm is analytic on a neighborhood
of the whole proxy closure. -/
theorem analyticOnNhd_proxy_preceding_logarithm (B : CoupledProxyFamily G)
    (i : ι) (hp : 0 < p.val) :
    AnalyticOnNhd ℂ (B.logarithm i (previousLevel p hp)) (closure (B.domain i)) := by
  apply B.logarithm_holomorphic i (previousLevel p hp)
  right
  dsimp only [previousLevel]
  omega

/-- Every admitted subdomain automatically has the analytic and closure
continuity input for the preceding-coordinate rectangle weight. -/
theorem diffContOnCl_proxy_preceding_logarithm (B : CoupledProxyFamily G)
    (i : ι) (hp : 0 < p.val) {U : Set ℂ} (hU : U ⊆ B.domain i) :
    DiffContOnCl ℂ (B.logarithm i (previousLevel p hp)) U := by
  have h := analyticOnNhd_proxy_preceding_logarithm B i hp
  exact ⟨h.differentiableOn.mono (hU.trans subset_closure), h.continuousOn.mono (closure_mono hU)⟩

/-- On an actual preceding-fringe target the existing preceding proxy
is close to the exact pure outer logarithm, with its original error. -/
theorem norm_preceding_logarithm_sub_outer_on_fringe (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} (hp : 0 < p.val) {z : ℂ}
    (hz : z ∈ precedingFringeTargets B i sign hp) :
    ‖B.logarithm i (previousLevel p hp) z -
      ((A.test i).geometry.determination sign p).logarithm (previousLevel p hp) z‖ ≤ B.error.value z.re := by
  have hindex : p ≤ previousLevel p hp ∨ (previousLevel p hp).val + 1 = p.val := by
    right
    dsimp only [previousLevel]
    omega
  have h := B.logarithm_approximation i (previousLevel p hp) z hindex ⟨sign, hz.1⟩
  rw [B.raw_log_piece i sign p (previousLevel p hp) z le_rfl
    (precedingFringeTargets_mem_outer_interior B hp hz) hz.1] at h
  exact h

/-- On the real ray the actual preceding proxy is close to the selected
real reference logarithm. The only errors are the original geometric and
proxy errors, with no new correction or lift choice. -/
theorem norm_preceding_logarithm_sub_reference_on_real (B : CoupledProxyFamily G)
    (i : ι) (hp : 0 < p.val) {u : ℝ} (hu : (B.narrowing i).geometry.commonStart < u) :
    ‖B.logarithm i (previousLevel p hp) u -
      ((A.test i).path.referenceLog (previousLevel p hp) u : ℂ)‖ ≤
        (A.test i).geometry.error.value u + B.error.value u := by
  have hz := (real_mem_coupledDomain_iff (B.narrowing i).geometry true p u).mpr hu
  have hold := (B.narrowing i).coupled_subset true hz
  have hstart : (A.test i).geometry.commonStart < u :=
    (real_mem_coupledDomain_iff (A.test i).geometry true p u).mp hold
  have hrootStart : ((A.test i).geometry.room true C.firstBand).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hroot := (A.test i).geometry.root_ray C.firstBand C.firstBand_zero true u hrootStart
  have hpiece : (u : ℂ) ∈ coupledInterior (A.test i).geometry true C.firstBand p := by
    refine ⟨hroot, ?_, ?_⟩
    · intro h
      rw [C.firstBand_zero] at h
      omega
    · intro _
      have hsmall := ((A.test i).geometry.room true C.firstBand).collar_small u hrootStart
      simpa only [signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re] using
        (show 0 < ((A.test i).geometry.room true C.firstBand).good u -
          ((A.test i).geometry.room true C.firstBand).collarWidth u by linarith)
  have hrootp : C.firstBand ≤ p := by change C.firstBand.val ≤ p.val; rw [C.firstBand_zero]; omega
  have hrootprev : C.firstBand ≤ previousLevel p hp := by
    change C.firstBand.val ≤ (previousLevel p hp).val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  have hindex : p ≤ previousLevel p hp ∨ (previousLevel p hp).val + 1 = p.val := by
    right
    dsimp only [previousLevel]
    omega
  have hproxy := B.logarithm_approximation i (previousLevel p hp) u hindex ⟨true, hz⟩
  rw [B.raw_log_piece i true C.firstBand (previousLevel p hp) u hrootp hpiece hz] at hproxy
  have hreal := (A.test i).geometry.angular_real true C.firstBand (previousLevel p hp) u hrootprev hroot
  have him := (A.test i).geometry.angular_imaginary true C.firstBand (previousLevel p hp) u hrootprev hroot
  simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, zero_mul, mul_zero, sub_zero] at hreal him
  have hraw : ‖((A.test i).geometry.determination true C.firstBand).logarithm (previousLevel p hp) u -
      ((A.test i).path.referenceLog (previousLevel p hp) u : ℂ)‖ ≤ (A.test i).geometry.error.value u := by
    calc
      _ ≤ _ := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (A.test i).geometry.error.value u + 0 := by
        simpa only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] using
          add_le_add hreal him
      _ = _ := add_zero _
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hproxy hraw).trans_eq (add_comm _ _))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.mem_coupledDomain_of_nonneg_height_lt_good
#print axioms Hilbert16.Separation.mem_coupledDomain_of_nonneg_height_lt_side
#print axioms Hilbert16.Separation.isOpen_outerSideStrip
#print axioms Hilbert16.Separation.outerSideStrip_subset_fullCoupledDomain
#print axioms Hilbert16.Separation.proxy_vertical_segment_mem_domain
#print axioms Hilbert16.Separation.analyticOnNhd_proxy_preceding_logarithm
#print axioms Hilbert16.Separation.diffContOnCl_proxy_preceding_logarithm
#print axioms Hilbert16.Separation.norm_preceding_logarithm_sub_outer_on_fringe
#print axioms Hilbert16.Separation.norm_preceding_logarithm_sub_reference_on_real
