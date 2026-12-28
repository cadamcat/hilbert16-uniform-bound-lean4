import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Constructions
import Hilbert16.Preparation.Statements
/-!
# Local closedness of analytic cells

Relative preimages of locally closed scalar conditions remain locally
closed under continuity on a locally closed domain. This gives local
closedness of analytic cylindrical cells by induction on their constructors.
-/

namespace Hilbert16.Preparation

open Set

/-- Relative preimages of locally closed scalar conditions are locally closed. -/
theorem ContinuousOn.isLocallyClosed_inter_preimage {n : ℕ}
    {D : Set (Space n)} {f : Space n → ℝ} {t : Set ℝ}
    (hf : ContinuousOn f D) (hD : IsLocallyClosed D)
    (ht : IsLocallyClosed t) :
    IsLocallyClosed (D ∩ f ⁻¹' t) := by
  have hf' : Continuous (fun x : D => f x) := hf.domRestrict
  have hpre : IsLocallyClosed {x : D | f x ∈ t} := ht.preimage hf'
  have hval : range (Subtype.val : D → Space n) = D := by
    ext x
    simp only [mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have him : IsLocallyClosed (Subtype.val '' {x : D | f x ∈ t}) :=
    hpre.image Topology.IsInducing.subtypeVal (by rwa [hval])
  convert him using 1
  ext x
  constructor
  · rintro ⟨hx, ht⟩
    exact ⟨⟨x, hx⟩, ht, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩

/-- Every analytic cylindrical cell is locally closed in its coordinate space. -/
theorem IsAnalyticCell.isLocallyClosed {n : ℕ} {C : Set (Space n)}
    (hC : IsAnalyticCell C) : IsLocallyClosed C := by
  have hi (d : ℕ) : Continuous (Fin.init : Space (d + 1) → Space d) :=
    (continuous_id : Continuous (fun z : Space (d + 1) => z)).finInit
  have hrel {d : ℕ} {B : Set (Space d)} (hB : IsLocallyClosed B)
      (f : Space d → ℝ) (hf : ContinuousOn f B) (t : Set ℝ)
      (ht : IsLocallyClosed t) :
      IsLocallyClosed {z : Space (d + 1) |
        Fin.init z ∈ B ∧ z (Fin.last d) - f (Fin.init z) ∈ t} := by
    let D : Set (Space (d + 1)) := Fin.init ⁻¹' B
    have hD : IsLocallyClosed D := hB.preimage (hi d)
    have hc : ContinuousOn (fun z : Space (d + 1) =>
        z (Fin.last d) - f (Fin.init z)) D :=
      (continuous_apply (Fin.last d)).continuousOn.sub
        (hf.comp (hi d).continuousOn (fun _ hz => hz))
    change IsLocallyClosed (D ∩
      (fun z : Space (d + 1) => z (Fin.last d) - f (Fin.init z)) ⁻¹' t)
    exact ContinuousOn.isLocallyClosed_inter_preimage hc hD ht
  induction hC with
  | point => exact isOpen_univ.isLocallyClosed
  | @graph d B _hB f _hf ha ih =>
      simpa only [mem_singleton_iff, sub_eq_zero] using
        hrel ih f ha.continuousOn ({0} : Set ℝ) isClosed_singleton.isLocallyClosed
  | @band d B _hB f g _hf _hg haf hag _hlt ih =>
      have hlo := hrel ih f haf.continuousOn (Ioi 0) isOpen_Ioi.isLocallyClosed
      have hhi := hrel ih g hag.continuousOn (Iio 0) isOpen_Iio.isLocallyClosed
      convert hlo.inter hhi using 1
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioi, mem_Iio, sub_pos, sub_neg]
      constructor
      · rintro ⟨hz, hlo, hhi⟩
        exact ⟨⟨hz, hlo⟩, hz, hhi⟩
      · rintro ⟨⟨hz, hlo⟩, _, hhi⟩
        exact ⟨hz, hlo, hhi⟩
  | @upperRegion d B _hB f _hf ha ih =>
      simpa only [mem_Ioi, sub_pos] using
        hrel ih f ha.continuousOn (Ioi 0) isOpen_Ioi.isLocallyClosed
  | @lowerRegion d B _hB f _hf ha ih =>
      simpa only [mem_Iio, sub_neg] using
        hrel ih f ha.continuousOn (Iio 0) isOpen_Iio.isLocallyClosed
  | @cylinder d B _hB ih => exact ih.preimage (hi d)

end Hilbert16.Preparation
