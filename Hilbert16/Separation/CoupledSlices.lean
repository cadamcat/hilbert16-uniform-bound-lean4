import Mathlib.Data.Finset.Max
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Separation.OuterPacket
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

end Hilbert16.Separation
