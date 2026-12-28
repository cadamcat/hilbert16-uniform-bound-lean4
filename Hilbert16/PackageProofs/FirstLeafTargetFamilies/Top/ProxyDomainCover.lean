import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ProxyDomainGeometry
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
/-!
# The nonnegative slices of the full proxy domain

The overlapping band pieces fill the interval from the real ray to the
outer side. Approaching that side from within gives its actual closure.
Source: 03-separation.tex:270–294,321–433,825–848.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.WeightedMaximum

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The last band whose lower boundary lies below the point supplies it. -/
theorem leaf_mem_coupled_of_nonnegative_side (geometry : AngularGeometry P)
    (sign : Bool) (p : Fin m) {z : ℂ} (hstart : geometry.commonStart < z.re)
    (hheight : 0 ≤ signedHeight sign z)
    (hside : signedHeight sign z < (geometry.room sign p).side z.re) :
    z ∈ coupledDomain geometry sign p := by
  classical
  let root : Fin m := ⟨0, by have := p.isLt; omega⟩
  have hrootStart : (geometry.room sign root).start < z.re := by
    rwa [geometry.common_start]
  have hrootRay := geometry.root_ray root rfl sign z.re hrootStart
  have hrootLower : (geometry.room sign root).lower z.re < 0 := by
    simpa only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero] using hrootRay.2.1
  let bands := Finset.univ.filter (fun j : Fin m =>
    j ≤ p ∧ (geometry.room sign j).lower z.re < signedHeight sign z)
  have hbands : bands.Nonempty := by
    refine ⟨root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hrootLower.trans_le hheight⟩⟩
    change 0 ≤ p.val
    omega
  let j := bands.max' hbands
  have hjmem : j ∈ bands := Finset.max'_mem bands hbands
  obtain ⟨hjp, hlower⟩ := (Finset.mem_filter.mp hjmem).2
  have hjstart : (geometry.room sign j).start < z.re := by
    rwa [geometry.common_start]
  have horder := (geometry.room sign j).ordered z.re hjstart
  have hwidth := (geometry.room sign j).side_positive z.re hjstart
  by_cases hj : j < p
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    have hnextp : next ≤ p := by change j.val + 1 ≤ p.val; change j.val < p.val at hj; omega
    have hnextLower : signedHeight sign z ≤ (geometry.room sign next).lower z.re := by
      by_contra h
      have hnmem : next ∈ bands := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hnextp, lt_of_not_ge h⟩
      have hnle : next ≤ j := Finset.le_max' bands next hnmem
      change j.val + 1 ≤ j.val at hnle
      omega
    have henter : (geometry.room sign next).lower z.re =
        (geometry.room sign j).good z.re - (geometry.room sign j).collarWidth z.re := by
      simpa only [next, Nat.add_sub_cancel_right] using
        geometry.entering_boundary sign next (by dsimp only [next]; omega) z.re hstart
    rw [henter] at hnextLower
    have hcollar := (geometry.room sign j).collar_positive z.re hjstart
    have hstop : signedHeight sign z <
        (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re := by
      linarith
    refine ⟨j, hjp, ⟨hjstart, hlower, ?_⟩, ?_⟩
    · linarith [horder.2.1, horder.2.2]
    · simpa only [ite_eq_left hj] using hstop
  · have hjpEq : j = p := le_antisymm hjp (le_of_not_gt hj)
    have hsidej : signedHeight sign z < (geometry.room sign j).side z.re := by
      simpa only [hjpEq] using hside
    refine ⟨j, hjp, ⟨hjstart, hlower, ?_⟩, ?_⟩
    · linarith [horder.2.2]
    · simpa only [ite_eq_right hj] using hside


/-- The actual outer-side point belongs to its lateral coupled closure. -/
theorem leaf_side_mem_coupled_closure (Q : AngularGeometry P) (sign : Bool)
    (p : Fin m) {u : ℝ} (hu : Q.commonStart < u) :
    atHeight sign u ((Q.room sign p).side u) ∈ closure (coupledDomain Q sign p) := by
  let s := (Q.room sign p).side u
  have hroom : (Q.room sign p).start < u := by rwa [Q.common_start]
  have hgood := ((Q.room sign p).collar_small u hroom).1
  have hcollar := (Q.room sign p).collar_positive u hroom
  have hwidth := (Q.room sign p).side_positive u hroom
  have horder := ((Q.room sign p).ordered u hroom).2.1
  have hs : 0 < s := by dsimp only [s]; linarith
  have hcont : Continuous (fun h : ℝ => atHeight sign u h) := by unfold atHeight; fun_prop
  have hsub : (fun h : ℝ => atHeight sign u h) '' Ioo 0 s ⊆ coupledDomain Q sign p := by
    rintro _ ⟨h, hh, rfl⟩
    exact leaf_mem_coupled_of_nonnegative_side Q sign p
      (by simpa only [atHeight_re] using hu)
      (by simpa only [signedHeight_atHeight] using hh.1.le)
      (by simpa only [signedHeight_atHeight, atHeight_re] using hh.2)
  have hscl : s ∈ closure (Ioo 0 s) := by rw [closure_Ioo hs.ne]; exact ⟨hs.le, le_rfl⟩
  exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨s, hscl, rfl⟩)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
