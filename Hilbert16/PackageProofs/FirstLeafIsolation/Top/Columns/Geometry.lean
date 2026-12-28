import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
/-!
# Angular geometry of the fixed coupled domain

Source: 03-separation.tex:270–294,799–817.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.WeightedMaximum
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The root band index. -/
def rootIndex {m : ℕ} (p : Fin m) : Fin m := ⟨0, by have := p.isLt; omega⟩

/-- Lower room edges increase with the band index. -/
theorem lower_root_le (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) (j : Fin m) :
    (geometry.room sign (rootIndex j)).lower u ≤ (geometry.room sign j).lower u := by
  obtain ⟨n, hn⟩ := j
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hprev : n < m := by omega
    have h1 := ih hprev
    have hj0 : 0 < (⟨n + 1, hn⟩ : Fin m).val := by simp
    have henter := geometry.entering_boundary sign ⟨n + 1, hn⟩ hj0 u hu
    have hstart : (geometry.room sign ⟨n, hprev⟩).start < u := by
      rw [geometry.common_start]; exact hu
    have hord := ((geometry.room sign ⟨n, hprev⟩).ordered u hstart).1
    have heq : (⟨(n + 1) - 1, by omega⟩ : Fin m) = ⟨n, hprev⟩ := Fin.ext (by simp)
    rw [heq] at henter
    have hroot : rootIndex (⟨n + 1, hn⟩ : Fin m) = rootIndex (⟨n, hprev⟩ : Fin m) := rfl
    rw [hroot, henter]
    have hc := (geometry.room sign ⟨n, hprev⟩).collar_positive u hstart
    linarith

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

/-- A point after the common start lies in the coupled domain exactly when
its height lies strictly between the root lower edge and the outer side. -/
theorem mem_coupledDomain_iff (geometry : AngularGeometry P) {sign : Bool} {p : Fin m}
    {z : ℂ} (hstart : geometry.commonStart < z.re) :
    z ∈ coupledDomain geometry sign p ↔
      (geometry.room sign (rootIndex p)).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (geometry.room sign p).side z.re := by
  have hroom (l : Fin m) : (geometry.room sign l).start < z.re := by
    rw [geometry.common_start]; exact hstart
  constructor
  · intro hz
    obtain ⟨j, hjp, hband, htop⟩ := id hz
    have hlow := lower_root_le geometry sign hstart j
    have hroot : rootIndex j = rootIndex p := rfl
    rw [hroot] at hlow
    exact ⟨hlow.trans_lt hband.2.1, Hilbert16.PackageProofs.SourceEnvelope.coupledDomain_below_outer_side geometry hz⟩
  · rintro ⟨hlow, hside⟩
    rcases le_or_gt 0 (signedHeight sign z) with hnn | hneg
    · exact mem_coupledDomain_of_nonneg_below_outer_side geometry sign p hstart hnn hside
    · set r := rootIndex p with hr
      have hrp : r ≤ p := by change 0 ≤ p.val; omega
      have hgood := ((geometry.room sign r).collar_small z.re (hroom r)).1
      have hordr := (geometry.room sign r).ordered z.re (hroom r)
      have hcr := (geometry.room sign r).collar_positive z.re (hroom r)
      have hsr := (geometry.room sign r).side_positive z.re (hroom r)
      refine ⟨r, hrp, ⟨hroom r, hlow, by linarith⟩, ?_⟩
      split_ifs with hrlt
      · linarith
      · exact hside

/-- The closure of a coupled domain lies between its two continuous edges. -/
theorem closure_coupledDomain_subset (geometry : AngularGeometry P) (sign : Bool) (p : Fin m) :
    closure (coupledDomain geometry sign p) ⊆
      {z : ℂ | geometry.commonStart ≤ z.re ∧
        (geometry.room sign (rootIndex p)).lower z.re ≤ signedHeight sign z ∧
        signedHeight sign z ≤ (geometry.room sign p).side z.re} := by
  have hheight : Continuous (fun z : ℂ => signedHeight sign z) := by
    unfold signedHeight
    cases sign <;> fun_prop
  apply closure_minimal
  · intro z hz
    obtain ⟨j, _, hband, _⟩ := id hz
    have hstart : geometry.commonStart < z.re := by
      rw [← geometry.common_start sign j]; exact hband.1
    obtain ⟨h1, h2⟩ := (mem_coupledDomain_iff geometry hstart).mp hz
    exact ⟨hstart.le, h1.le, h2.le⟩
  · refine (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le ((geometry.room sign (rootIndex p)).continuous_lower.comp
        Complex.continuous_re) hheight).inter
        (isClosed_le hheight ((geometry.room sign p).continuous_side.comp Complex.continuous_re)))

/-- After the common start the two edges are distinct. -/
theorem lower_root_lt_side (geometry : AngularGeometry P) (sign : Bool) (p : Fin m) {u : ℝ}
    (hu : geometry.commonStart < u) :
    (geometry.room sign (rootIndex p)).lower u < (geometry.room sign p).side u := by
  have hroom (l : Fin m) : (geometry.room sign l).start < u := by
    rw [geometry.common_start]; exact hu
  have hlow := lower_root_le geometry sign hu p
  have hroot : rootIndex p = rootIndex p := rfl
  have hord := (geometry.room sign p).ordered u (hroom p)
  have hc := (geometry.room sign p).collar_positive u (hroom p)
  have hs := (geometry.room sign p).side_positive u (hroom p)
  linarith

/-- After the common start every column point between the two edges, both
edges included, is in the closure of the coupled domain. -/
theorem atHeight_mem_closure_coupledDomain (geometry : AngularGeometry P) (sign : Bool)
    (p : Fin m) {u h : ℝ} (hu : geometry.commonStart < u)
    (hlow : (geometry.room sign (rootIndex p)).lower u ≤ h)
    (hside : h ≤ (geometry.room sign p).side u) :
    atHeight sign u h ∈ closure (coupledDomain geometry sign p) := by
  have hlt := lower_root_lt_side geometry sign p hu
  set φ : ℝ → ℂ := fun t => atHeight sign u t with hφ
  have hφc : Continuous φ := by
    simp only [hφ, atHeight]; fun_prop
  have himage : φ '' Ioo ((geometry.room sign (rootIndex p)).lower u)
      ((geometry.room sign p).side u) ⊆ coupledDomain geometry sign p := by
    rintro w ⟨t, ht, rfl⟩
    have hre : geometry.commonStart < (atHeight sign u t).re := by rw [atHeight_re]; exact hu
    rw [mem_coupledDomain_iff geometry hre, atHeight_re, signedHeight_atHeight]
    exact ht
  have hmem : h ∈ closure (Ioo ((geometry.room sign (rootIndex p)).lower u)
      ((geometry.room sign p).side u)) := by
    rw [closure_Ioo hlt.ne]; exact ⟨hlow, hside⟩
  exact closure_mono himage (image_closure_subset_closure_image hφc ⟨_, hmem, rfl⟩)


end Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns
