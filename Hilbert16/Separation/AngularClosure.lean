import Mathlib.Data.Finset.Max
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.RootNarrowing
/-!
The overlapping angular bands fill the interval between the real ray and
the outer side. Strict continuous side margins and a later left start
therefore place a whole complex closure in a clipped forward domain.
These are the geometric containment inputs for the holomorphic corrections
in §3, lines 413–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every point of nonnegative signed height below the outer side is in
the coupled domain. The selected band is the last whose lower boundary
lies below the point, using the overlap at every inner join. -/
theorem mem_coupledDomain_of_nonneg_below_outer_side (geometry : AngularGeometry P)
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

/-- With nonnegative signed height, clipping the root does not remove
any point below the outer side. -/
theorem mem_rootClipped_coupledDomain_of_nonneg_below_outer_side
    (geometry : AngularGeometry P) (sign : Bool) (p : Fin m) {z : ℂ}
    (hstart : geometry.commonStart < z.re) (hheight : 0 ≤ signedHeight sign z)
    (hside : signedHeight sign z < (geometry.room sign p).side z.re) :
    z ∈ coupledDomain (rootClippedGeometry geometry) sign p := by
  obtain ⟨j, hjp, hband, hstop⟩ :=
    mem_coupledDomain_of_nonneg_below_outer_side geometry sign p hstart hheight hside
  exact ⟨j, hjp, mem_rootClippedRoom_of_nonneg geometry hband hheight, hstop⟩

/-- Strict bounds by both actual lateral outer sides suffice for
membership in the full clipped coupled domain. -/
theorem mem_rootClipped_fullCoupledDomain_of_side_bounds (geometry : AngularGeometry P)
    (p : Fin m) {z : ℂ} (hstart : geometry.commonStart < z.re)
    (hside : ∀ sign, signedHeight sign z < (geometry.room sign p).side z.re) :
    z ∈ fullCoupledDomain (rootClippedGeometry geometry) p := by
  by_cases hheight : 0 ≤ z.im
  · have hnonneg : 0 ≤ signedHeight true z := by
      simpa [signedHeight, lateralSign] using hheight
    exact ⟨true, mem_rootClipped_coupledDomain_of_nonneg_below_outer_side
      geometry true p hstart hnonneg (hside true)⟩
  · have hnonneg : 0 ≤ signedHeight false z := by
      simpa [signedHeight, lateralSign] using neg_nonneg.mpr (lt_of_not_ge hheight).le
    exact ⟨false, mem_rootClipped_coupledDomain_of_nonneg_below_outer_side
      geometry false p hstart hnonneg (hside false)⟩

/-- Continuous lateral side bounds strictly inside the actual outer
sides, together with a strict left margin, put the entire complex closure
of a set inside the clipped analytic cut. -/
theorem closure_subset_rootClipped_forward_cut (geometry : AngularGeometry P)
    (p : Fin m) {s : Set ℂ} {start cut : ℝ} (side : Bool → ℝ → ℝ)
    (hsideContinuous : ∀ sign, Continuous (side sign))
    (hstart : geometry.commonStart < start) (hcut : cut < start)
    (hmargin : ∀ sign u, start ≤ u → side sign u < (geometry.room sign p).side u)
    (hs : ∀ z ∈ s, start ≤ z.re ∧ ∀ sign, signedHeight sign z ≤ side sign z.re) :
    closure s ⊆ fullCoupledDomain (rootClippedGeometry geometry) p ∩
      {z : ℂ | cut < z.re} := by
  intro z hz
  have hreal : start ≤ z.re :=
    closure_minimal (fun w hw => (hs w hw).1)
      (isClosed_le continuous_const Complex.continuous_re) hz
  have hheight (sign : Bool) : signedHeight sign z ≤ side sign z.re :=
    closure_minimal (fun w hw => (hs w hw).2 sign)
      (isClosed_le (show Continuous (signedHeight sign) from
        continuous_const.mul Complex.continuous_im)
        ((hsideContinuous sign).comp Complex.continuous_re)) hz
  exact ⟨mem_rootClipped_fullCoupledDomain_of_side_bounds geometry p
    (hstart.trans_le hreal) (fun sign => (hheight sign).trans_lt (hmargin sign z.re hreal)),
    hcut.trans_le hreal⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.mem_coupledDomain_of_nonneg_below_outer_side
#print axioms Hilbert16.Separation.mem_rootClipped_coupledDomain_of_nonneg_below_outer_side
#print axioms Hilbert16.Separation.mem_rootClipped_fullCoupledDomain_of_side_bounds
#print axioms Hilbert16.Separation.closure_subset_rootClipped_forward_cut
