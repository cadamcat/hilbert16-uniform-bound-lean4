import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeightGeometry
/-!
# Central geometry of the lateral overlap

A point in both lateral coupled domains lies in both original central
rooms, below both good contours.
Source: 03-separation.tex:114–120,270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem signedHeight_positive_of_nonroot {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} (hj : 0 < j.val) {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) : 0 < signedHeight sign z := by
  have hu : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1
  let previous : Fin m := ⟨j.val - 1, by omega⟩
  have hpstart : (geometry.room sign previous).start < z.re := by
    rw [geometry.common_start]; exact hu
  have hsmall := (geometry.room sign previous).collar_small z.re hpstart
  have henter := geometry.entering_boundary sign j hj z.re hu
  have hlower := hz.2.1
  rw [henter] at hlower
  change (geometry.room sign previous).good z.re -
    (geometry.room sign previous).collarWidth z.re < signedHeight sign z at hlower
  linarith

theorem both_signedHeights_le_good {p : Fin m}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {z : ℂ} (hz : z ∈ coupledDomain T.geometry true p ∩ coupledDomain T.geometry false p) :
    signedHeight true z ≤ (T.geometry.room true C.firstBand).good z.re ∧
    signedHeight false z ≤ (T.geometry.room false C.firstBand).good z.re ∧
    z ∈ (T.geometry.room true C.firstBand).domain ∧
    z ∈ (T.geometry.room false C.firstBand).domain := by
  have hflip : signedHeight false z = -signedHeight true z := by
    simp [signedHeight, lateralSign]
  have hsum : signedHeight true z + signedHeight false z = 0 := by
    rw [hflip]
    ring
  have hcases : signedHeight true z ≤ 0 ∨ signedHeight false z ≤ 0 := by
    by_cases h : signedHeight true z ≤ 0
    · exact Or.inl h
    · right
      have hpos : 0 < signedHeight true z := lt_of_not_ge h
      linarith
  have hside (s : Bool) (hneg : signedHeight s z ≤ 0)
      (hz_s : z ∈ coupledDomain T.geometry s p)
      (hz_opp : z ∈ coupledDomain T.geometry (!s) p) :
      signedHeight s z ≤ (T.geometry.room s C.firstBand).good z.re ∧
      signedHeight (!s) z ≤ (T.geometry.room (!s) C.firstBand).good z.re ∧
      z ∈ (T.geometry.room s C.firstBand).domain ∧
      z ∈ (T.geometry.room (!s) C.firstBand).domain := by
    obtain ⟨j, hjp, hzj, hstop⟩ := hz_s
    have hj0 : j.val = 0 := by
      by_contra hj
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
      have hpos := signedHeight_positive_of_nonroot T.geometry hjpos hzj
      linarith
    have hjroot : j = C.firstBand := by
      apply Fin.ext
      rw [hj0, C.firstBand_zero]
    have hz_s_dom : z ∈ (T.geometry.room s C.firstBand).domain := by
      rwa [← hjroot]
    have hstart : T.geometry.commonStart < z.re := by
      simpa only [T.geometry.common_start] using hz_s_dom.1
    have hs_start : (T.geometry.room s C.firstBand).start < z.re := by
      rwa [T.geometry.common_start]
    have hgood_pos : 0 < (T.geometry.room s C.firstBand).good z.re :=
      (T.geometry.room s C.firstBand).collar_small z.re hs_start |>.1
    have hs_le : signedHeight s z ≤ (T.geometry.room s C.firstBand).good z.re :=
      hneg.trans hgood_pos.le
    have hflip_s : signedHeight (!s) z = -signedHeight s z := by
      cases s <;> simp [signedHeight, lateralSign]
    have hlower_bound : (T.geometry.room s C.firstBand).lower z.re < signedHeight s z :=
      hz_s_dom.2.1
    have hopp_height_lt : signedHeight (!s) z < -(T.geometry.room s C.firstBand).lower z.re := by
      rw [hflip_s]
      linarith
    have hfirst_low := T.geometry.first_lower C.firstBand C.firstBand_zero s z.re hstart
    have hopp_le : signedHeight (!s) z ≤ (T.geometry.room (!s) C.firstBand).good z.re :=
      (hopp_height_lt.trans_le hfirst_low).le
    have hopp_start : (T.geometry.room (!s) C.firstBand).start < z.re := by
      rwa [T.geometry.common_start]
    have hroot_ray := T.geometry.root_ray C.firstBand C.firstBand_zero (!s) z.re hopp_start
    have hlower_opp : (T.geometry.room (!s) C.firstBand).lower z.re < 0 := by
      simpa only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero] using hroot_ray.2.1
    have hopp_height_nonneg : 0 ≤ signedHeight (!s) z := by
      rw [hflip_s]
      linarith
    have hopp_ordered := (T.geometry.room (!s) C.firstBand).ordered z.re hopp_start
    have hw_opp := (T.geometry.room (!s) C.firstBand).collar_positive z.re hopp_start
    have hsw_opp := (T.geometry.room (!s) C.firstBand).side_positive z.re hopp_start
    have hz_opp_dom : z ∈ (T.geometry.room (!s) C.firstBand).domain := by
      refine ⟨hopp_start, hlower_opp.trans_le hopp_height_nonneg, ?_⟩
      exact (hopp_height_lt.trans_le hfirst_low).trans (by linarith [hopp_ordered.2.1, hopp_ordered.2.2, hw_opp, hsw_opp])
    exact ⟨hs_le, hopp_le, hz_s_dom, hz_opp_dom⟩
  cases hcases with
  | inl hT =>
    exact hside true hT hz.1 hz.2
  | inr hF =>
    have ⟨hF_le, hT_le, hzF_dom, hzT_dom⟩ := hside false hF hz.2 hz.1
    exact ⟨hT_le, hF_le, hzT_dom, hzF_dom⟩


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
