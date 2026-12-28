import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.SourceGeometry
/-!
Angular narrowings with clipped rooms retain the clipped lateral domains.
Their full union is exactly the region between both inward side graphs,
without any continuity assumption on collar widths.
Source: §3, lines 413–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {geometry : AngularGeometry P} {p : Fin m}

/-- If every narrowed room stays in its clipped original room, then
each narrowed lateral domain stays in the same clipped lateral domain. -/
theorem angularNarrowing_coupled_subset_rootClipped (N : AngularNarrowing geometry p)
    (hdomains : ∀ sign j,
      (N.geometry.room sign j).domain ⊆ (rootClippedRoom geometry sign j).domain)
    (sign : Bool) :
    coupledDomain N.geometry sign p ⊆ coupledDomain (rootClippedGeometry geometry) sign p := by
  let root : Fin m := ⟨0, by have := p.isLt; omega⟩
  intro z hz
  have horiginal := N.coupled_subset sign hz
  apply (rootClipped_coupledDomain_eq_inter geometry (root := root) rfl sign p).superset
  refine ⟨horiginal, ?_⟩
  change -(geometry.room (!sign) root).good z.re / 4 < signedHeight sign z
  obtain ⟨j, _, hband, _⟩ := hz
  have hclip := hdomains sign j hband
  by_cases hj : j = root
  · subst j
    have hlower := hclip.2.1
    change max ((geometry.room sign root).lower z.re)
      (-(geometry.room (!sign) root).good z.re / 4) < signedHeight sign z at hlower
    exact (le_max_right _ _).trans_lt hlower
  · have hjpos : 0 < j.val := by
      have hne : j.val ≠ root.val := fun h => hj (Fin.ext h)
      change j.val ≠ 0 at hne
      omega
    have hbandOld := rootClippedRoom_domain_subset geometry sign j hclip
    have hheight := signedHeight_positive_of_nonroot geometry hjpos hbandOld
    have hstart : (geometry.room (!sign) root).start < z.re := by
      have h := hbandOld.1
      rwa [geometry.common_start] at h ⊢
    have hgood := ((geometry.room (!sign) root).collar_small z.re hstart).1
    linarith

/-- The full narrowed domain is precisely the open region between its
two continuous inward sides. Only clipped room inclusion and the actual
outer-side projections are needed; no collar-width regularity is used. -/
theorem fullCoupledDomain_eq_inward_graph (N : AngularNarrowing geometry p)
    {start : ℝ} (hstart : geometry.commonStart ≤ start)
    (hNstart : N.geometry.commonStart = start)
    (hdomains : ∀ sign j,
      (N.geometry.room sign j).domain ⊆ (rootClippedRoom geometry sign j).domain)
    (side : Bool → ℝ → ℝ)
    (hNside : ∀ sign, (N.geometry.room sign p).side = side sign)
    (hside : ∀ sign u, start < u → (geometry.room sign p).good u < side sign u) :
    fullCoupledDomain N.geometry p =
      {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} := by
  let root : Fin m := ⟨0, by have := p.isLt; omega⟩
  ext z
  constructor
  · rintro ⟨sign, hz⟩
    have hclip := angularNarrowing_coupled_subset_rootClipped N hdomains sign hz
    have hlate : start < z.re := by
      obtain ⟨j, _, hband, _⟩ := hz
      simpa only [N.geometry.common_start, hNstart] using hband.1
    have hcommon := hstart.trans_lt hlate
    have hown := coupledDomain_below_outer_side N.geometry hz
    rw [hNside sign] at hown
    have hlower := rootClipped_coupled_height_lower geometry (root := root) rfl hclip
    have hnot : signedHeight (!sign) z = -signedHeight sign z := by
      cases sign <;> simp [signedHeight, lateralSign]
    have hopposite : signedHeight (!sign) z < side (!sign) z.re := by
      rw [hnot]
      by_cases hp : p = root
      · have hrootStart : (geometry.room (!sign) root).start < z.re := by
          rwa [geometry.common_start]
        have hgood := ((geometry.room (!sign) root).collar_small z.re hrootStart).1
        have hsideRoot := hside (!sign) z.re hlate
        rw [hp] at hsideRoot
        linarith
      · have hppos : 0 < p.val := by
          have hne : p.val ≠ root.val := fun h => hp (Fin.ext h)
          change p.val ≠ 0 at hne
          omega
        have hquarter := root_quarter_lt_nonroot_lower geometry (!sign)
          (root := root) rfl hppos hcommon
        have hpstart : (geometry.room (!sign) p).start < z.re := by
          rwa [geometry.common_start]
        have horder := ((geometry.room (!sign) p).ordered z.re hpstart).1
        have hwidth := (geometry.room (!sign) p).collar_positive z.re hpstart
        have hgood := hside (!sign) z.re hlate
        linarith
    refine ⟨hlate, ?_⟩
    intro s
    by_cases hs : s = sign
    · simpa only [hs] using hown
    · have hsnot : s = !sign := by
        cases sign <;> cases s
        · exact (hs rfl).elim
        · rfl
        · rfl
        · exact (hs rfl).elim
      rw [hsnot]
      exact hopposite
  · intro hz
    have hcommon : N.geometry.commonStart < z.re := by
      rw [hNstart]
      exact hz.1
    by_cases hheight : 0 ≤ z.im
    · refine ⟨true, mem_coupledDomain_of_nonneg_below_outer_side N.geometry true p
        hcommon ?_ ?_⟩
      · simpa [signedHeight, lateralSign] using hheight
      · rw [hNside true]
        exact hz.2 true
    · refine ⟨false, mem_coupledDomain_of_nonneg_below_outer_side N.geometry false p
        hcommon ?_ ?_⟩
      · simpa [signedHeight, lateralSign] using (neg_nonneg.mpr (lt_of_not_ge hheight).le)
      · rw [hNside false]
        exact hz.2 false

end Hilbert16.Separation

#print axioms Hilbert16.Separation.angularNarrowing_coupled_subset_rootClipped
#print axioms Hilbert16.Separation.fullCoupledDomain_eq_inward_graph
