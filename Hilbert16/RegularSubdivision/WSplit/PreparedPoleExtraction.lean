import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleCorrectionBounds
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedFarEstimates
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact extraction labels and small pole ratios on physical far pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The actual physical label supplies the matching small ratio, and
zero-displacement poles always lie on the large-state extraction branch.
Source: 09-subdivision.tex:213–233. -/
theorem PreparedPoleBand_w.far_pole_extraction_data (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) (H : ℝ), K < H →
      ∀ (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool) x,
      x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region →
      ∀ k : Fin (F.degree j.val),
        let label := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b k
        let pole := poleBandDisplacement_w F j i k (clockBasePoint P x)
        (label = false → pole ≠ 0) ∧
          ‖poleRatio pole label ((P.coordinate x).2 : ℂ)‖ < K / H := by
  obtain ⟨K, hK, hcompare⟩ := E.radius_comparison P
  refine ⟨K, hK, fun c H hHK b x hx k => ?_⟩
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hHpos : 0 < H := hKpos.trans hHK
  have hu : 0 < (P.coordinate x).2 := hpos x hx.1.1
  let r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree) := Sum.inl k
  let s := E.radiusScale c.val r (fun n => x (Fin.castAdd 2 n))
    ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)).coordinate x).1
  let pole := poleBandDisplacement_w F j i k (clockBasePoint P x)
  let label := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b k
  have hcomp : K⁻¹ * s ≤ ‖pole‖ ∧ ‖pole‖ ≤ K * s := hcompare c r x hx.1
  have hlow : s ≤ K * ‖pole‖ := by
    have h := mul_le_mul_of_nonneg_left hcomp.1 hKpos.le
    simpa only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hKpos), one_mul] using h
  have hcut : radiusFarCondition H (P.coordinate x).2 s label := by
    have h := hx.2 (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)
    simp only [PreparedPoleBand_w.physicalRadiusFamily, Equiv.symm_apply_apply] at h
    change radiusFarCondition H (P.coordinate x).2 s label at h
    exact h
  by_cases hpole : pole = 0
  · have hs0 : s = 0 := le_antisymm (by simpa only [hpole, norm_zero, mul_zero] using hlow)
      (E.radiusScale_nonnegative P c r x hx.1)
    have hlabel : label = true := by
      cases h : label
      · have hbad : H * (P.coordinate x).2 < 0 := by
          simpa only [h, radiusFarCondition, hs0] using hcut
        exact False.elim (not_lt_of_ge (mul_pos hHpos hu).le hbad)
      · rfl
    refine ⟨fun h => Bool.noConfusion (h.symm.trans hlabel), ?_⟩
    change ‖poleRatio pole label ((P.coordinate x).2 : ℂ)‖ < K / H
    simp only [hpole, hlabel, poleRatio, ↓reduceIte, zero_div, norm_zero]
    exact div_pos hKpos hHpos
  · have hρ : 0 < ‖pole‖ := norm_pos_iff.mpr hpole
    have hs : 0 < s := E.radiusScale_positive P c r x hx.1 hρ
    refine ⟨fun _ => hpole, ?_⟩
    change ‖poleRatio pole label ((P.coordinate x).2 : ℂ)‖ < K / H
    rw [norm_poleRatio_real pole label hu]
    cases hlabel : label
    · have hfar : H * (P.coordinate x).2 < s := by
        simpa only [hlabel, radiusFarCondition] using hcut
      exact lower_radius_ratio hKpos hHpos hs hlow hfar
    · have hfar : H * s < (P.coordinate x).2 := by
        simpa only [hlabel, radiusFarCondition] using hcut
      exact upper_radius_ratio hKpos hHpos hs hcomp.2 hfar

#print axioms PreparedPoleBand_w.far_pole_extraction_data

end Hilbert16.ScalarSubdivision
