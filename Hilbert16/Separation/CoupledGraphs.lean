import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.CoupledSlices
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterLeadingCutoffs
/-!
After the common start, a coupled domain is exactly the open region between
the lower edge of the root room and the outer side: the inner rooms overlap
across every join collar. Its closure therefore lies between the two
continuous edges, and on a column it is the closed interval between them.
Source: §3, lines 270–294.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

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
  · rintro ⟨j, hjp, hband, htop⟩
    have hlow := lower_root_le geometry sign hstart j
    have hroot : rootIndex j = rootIndex p := rfl
    rw [hroot] at hlow
    refine ⟨hlow.trans_lt hband.2.1, ?_⟩
    have hordp := (geometry.room sign p).ordered z.re (hroom p)
    have hsp := (geometry.room sign p).side_positive z.re (hroom p)
    split_ifs at htop with hj
    · have hmono := (collar_edges_mono geometry sign hstart hjp).1
      linarith
    · exact htop
  · rintro ⟨hlow, hside⟩
    rcases le_or_gt 0 (signedHeight sign z) with hnn | hneg
    · exact mem_coupledDomain_of_nonneg_height_lt_side geometry hstart hnn hside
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

/-- A column point strictly between the two edges at or after the common
start is in the closure of the coupled domain. -/
theorem mem_closure_coupledDomain_of_between (geometry : AngularGeometry P) {sign : Bool}
    {p : Fin m} {z : ℂ} (hstart : geometry.commonStart ≤ z.re)
    (hlow : (geometry.room sign (rootIndex p)).lower z.re < signedHeight sign z)
    (hside : signedHeight sign z < (geometry.room sign p).side z.re) :
    z ∈ closure (coupledDomain geometry sign p) := by
  have hheight (t : ℝ) : signedHeight sign (z + (t : ℂ)) = signedHeight sign z := by
    simp [signedHeight]
  have hre (t : ℝ) : (z + (t : ℂ)).re = z.re + t := by simp
  have htend : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 (z + ((0 : ℝ) : ℂ))) :=
      (continuous_const.add Complex.continuous_ofReal).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto htend
  have hlowc : Tendsto (fun t : ℝ => (geometry.room sign (rootIndex p)).lower (z.re + t))
      (𝓝 0) (𝓝 ((geometry.room sign (rootIndex p)).lower z.re)) := by
    have hc : Continuous (fun t : ℝ => (geometry.room sign (rootIndex p)).lower (z.re + t)) :=
      (geometry.room sign (rootIndex p)).continuous_lower.comp (continuous_const.add continuous_id)
    simpa using hc.tendsto 0
  have hsidec : Tendsto (fun t : ℝ => (geometry.room sign p).side (z.re + t))
      (𝓝 0) (𝓝 ((geometry.room sign p).side z.re)) := by
    have hc : Continuous (fun t : ℝ => (geometry.room sign p).side (z.re + t)) :=
      (geometry.room sign p).continuous_side.comp (continuous_const.add continuous_id)
    simpa using hc.tendsto 0
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (geometry.room sign (rootIndex p)).lower (z.re + t) < signedHeight sign z :=
    (hlowc.eventually (gt_mem_nhds hlow)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), signedHeight sign z < (geometry.room sign p).side (z.re + t) :=
    (hsidec.eventually (lt_mem_nhds hside)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2, self_mem_nhdsWithin] with t ht1 ht2 ht3
  have hpos : 0 < t := ht3
  have hst : geometry.commonStart < (z + (t : ℂ)).re := by rw [hre]; linarith
  rw [mem_coupledDomain_iff geometry hst, hre, hheight]
  exact ⟨ht1, ht2⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.mem_coupledDomain_iff
#print axioms Hilbert16.Separation.closure_coupledDomain_subset
#print axioms Hilbert16.Separation.mem_closure_coupledDomain_of_between

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The column points strictly between the two edges. -/
def columnSlice (geometry : AngularGeometry P) (sign : Bool) (p : Fin m) (u : ℝ) : Set ℂ :=
  {w : ℂ | w.re = u ∧ (geometry.room sign (rootIndex p)).lower u < signedHeight sign w ∧
    signedHeight sign w < (geometry.room sign p).side u}

theorem columnSlice_subset_closure (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : geometry.commonStart ≤ u) :
    columnSlice geometry sign p u ⊆ closure (coupledDomain geometry sign p) := by
  rintro w ⟨hre, hlow, hside⟩
  subst hre
  exact mem_closure_coupledDomain_of_between geometry hu hlow hside

/-- On a column with distinct edges, the closure of a coupled domain lies in
the closure of its open column slice. -/
theorem closure_coupledDomain_column_subset (geometry : AngularGeometry P) (sign : Bool)
    (p : Fin m) {u : ℝ}
    (hlt : (geometry.room sign (rootIndex p)).lower u < (geometry.room sign p).side u)
    {z : ℂ} (hz : z ∈ closure (coupledDomain geometry sign p)) (hre : z.re = u) :
    z ∈ closure (columnSlice geometry sign p u) := by
  obtain ⟨_, hlow, hside⟩ := closure_coupledDomain_subset geometry sign p hz
  rw [hre] at hlow hside
  set φ : ℝ → ℂ := fun t => atHeight sign u t with hφ
  have hφc : Continuous φ := by
    simp only [hφ, atHeight]; fun_prop
  have himage : φ '' Ioo ((geometry.room sign (rootIndex p)).lower u)
      ((geometry.room sign p).side u) ⊆ columnSlice geometry sign p u := by
    rintro w ⟨t, ht, rfl⟩
    refine ⟨atHeight_re sign u t, ?_, ?_⟩ <;> rw [signedHeight_atHeight]
    · exact ht.1
    · exact ht.2
  have hmem : signedHeight sign z ∈ closure (Ioo ((geometry.room sign (rootIndex p)).lower u)
      ((geometry.room sign p).side u)) := by
    rw [closure_Ioo hlt.ne]; exact ⟨hlow, hside⟩
  have hz' : z = φ (signedHeight sign z) := by
    simp only [hφ]; rw [← hre]; exact (atHeight_signedHeight sign z).symm
  rw [hz']
  exact closure_mono himage (image_closure_subset_closure_image hφc ⟨_, hmem, rfl⟩)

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

end Hilbert16.Separation

#print axioms Hilbert16.Separation.closure_coupledDomain_column_subset
