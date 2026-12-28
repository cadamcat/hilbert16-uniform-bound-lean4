import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlueGeometry
import Hilbert16.Separation.RateDefects
/-!
# Openness of the original first-child coupled domain

The entering boundary expresses the upper collar edge using continuous
contours. The coupled domain is the union of its two open band pieces.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The upper edge of the first collar is a continuous-contour expression. -/
theorem probe_first_upper_edge (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1) {u : ℝ}
    (hu : G.commonStart < u) :
    (G.room sign r).good u + (G.room sign r).collarWidth u =
      2 * (G.room sign r).good u - (G.room sign p).lower u := by
  have hpp : 0 < p.val := by omega
  have hprev : (⟨p.val - 1, by omega⟩ : Fin m) = r :=
    Fin.ext (by change p.val - 1 = r.val; omega)
  rw [G.entering_boundary sign p hpp u hu, hprev]
  ring

/-- The first coupled domain is the union of two explicitly open pieces. -/
theorem probe_first_domain_union (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1) :
    coupledDomain G sign p =
      ((G.room sign r).domain ∩ {z | signedHeight sign z <
        2 * (G.room sign r).good z.re - (G.room sign p).lower z.re}) ∪
      ((G.room sign p).domain ∩ {z | signedHeight sign z < (G.room sign p).side z.re}) := by
  have hrp : r < p := by change r.val < p.val; omega
  ext z
  simp only [mem_union, mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨j, hj, hz, hstop⟩
    by_cases hjr : j = r
    · subst j
      have hstart : G.commonStart < z.re := by simpa only [G.common_start] using hz.1
      refine Or.inl ⟨hz, ?_⟩
      rw [← probe_first_upper_edge G sign r p hr hp hstart]
      simpa only [ite_eq_left hrp] using hstop
    · have hjp : j = p := by
        apply Fin.ext
        have hne : j.val ≠ r.val := fun h => hjr (Fin.ext h)
        change j.val ≤ p.val at hj
        omega
      subst j
      exact Or.inr ⟨hz, by simpa only [lt_self_iff_false, ite_false] using hstop⟩
  · rintro (⟨hz, hstop⟩ | ⟨hz, hstop⟩)
    · refine ⟨r, hrp.le, hz, ?_⟩
      have hstart : G.commonStart < z.re := by simpa only [G.common_start] using hz.1
      simpa only [ite_eq_left hrp, probe_first_upper_edge G sign r p hr hp hstart] using hstop
    · exact ⟨p, le_rfl, hz, by simpa only [lt_self_iff_false, ite_false] using hstop⟩

/-- The original first-child coupled domain is open. -/
theorem probe_first_domain_isOpen (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1) :
    IsOpen (coupledDomain G sign p) := by
  rw [probe_first_domain_union G sign r p hr hp]
  have hh : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  have hedge : Continuous (fun z : ℂ =>
      2 * (G.room sign r).good z.re - (G.room sign p).lower z.re) :=
    (continuous_const.mul ((G.room sign r).continuous_good.comp Complex.continuous_re)).sub
      ((G.room sign p).continuous_lower.comp Complex.continuous_re)
  exact ((Hilbert16.Separation.bandRoom_domain_isOpen _).inter (isOpen_lt hh hedge)).union
    ((Hilbert16.Separation.bandRoom_domain_isOpen _).inter
      (isOpen_lt hh ((G.room sign p).continuous_side.comp Complex.continuous_re)))

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
