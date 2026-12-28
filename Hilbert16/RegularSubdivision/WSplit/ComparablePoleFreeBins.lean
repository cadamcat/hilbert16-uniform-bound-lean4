import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ComparableStateCharts
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.ScaledPoleGeometry
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparablePoleFreeBins
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Finite actual comparable bins with uniform larger pole-free disks -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- A finite physical subdivision of the comparable cut has centered
state bins and uniformly pole-free larger complex disks. Each disk bound
is valid on the actual projected meeting base of its bin.
Source: 09-subdivision.tex:271–289. -/
theorem PreparedPoleBand_w.comparable_poleFree_bins
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement_w F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (2 * H)⁻¹ / 8 ∧
      ∃ D : ScalarPieceSubdivision
        (comparableRadiusPiece _ (E.physicalRadiusFamily P c) H
          (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)),
        ∀ k, ∃ center : ℝ,
          let S := E.comparableScaledPiece P c hH hpos r
          D.piece k = centeredStateBinPiece S center δ ∧
          (∀ x ∈ (D.piece k).region, |((D.piece k).coordinate x).2| < δ) ∧
          ∀ v ∈ stateBinMeetingBase S center δ, ∀ l, ∀ z : ℂ,
            ‖z‖ < 2 * δ → (2 * H)⁻¹ / 2 <
              ‖z - (E.scaledPole c.val r l v - (center : ℂ))‖ := by
  let S := E.comparableScaledPiece P c hH hpos r
  let ρ : ℝ := (2 * H)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (by positivity)
  let δ : ℝ := ρ / 16
  have hδ : 0 < δ := div_pos hρ (by norm_num)
  have hδρ : δ < ρ / 8 := by dsimp only [δ]; linarith
  have hstate : ∀ x ∈ S.region, (S.coordinate x).2 ∈ Icc ρ (2 * H) := by
    intro x hx
    have h := E.comparableScaledPiece_state_bounds P c hH hpos r x hx
    exact ⟨h.1.le, h.2.le⟩
  obtain ⟨B, hB⟩ := exists_centeredStateBinSubdivision S ρ (2 * H) hstate hδ
  let D : ScalarPieceSubdivision
      (comparableRadiusPiece _ (E.physicalRadiusFamily P c) H
        (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)) := {
    count := B.count
    piece := B.piece
    subset := B.subset
    dense := B.dense }
  refine ⟨δ, hδ, hδρ, D, fun k => ?_⟩
  obtain ⟨center, hk⟩ := hB k
  refine ⟨center, hk, ?_, fun v hv l z hz => ?_⟩
  · intro x hx
    rw [hk] at hx ⊢
    exact centeredStateBinPiece_state_small S center δ hx
  · have hz' : ‖(z + (center : ℂ)) - (center : ℂ)‖ < 2 * δ := by simpa using hz
    have h := stateBinMeetingBase_pole_free S (E.scaledPole c.val r) hρ hδρ
      (fun x hx l => E.comparableScaledPiece_pole_distance P c hH hpos hsep r x hx l)
      center hv l hz'
    have heq : z + (center : ℂ) - E.scaledPole c.val r l v =
        z - (E.scaledPole c.val r l v - (center : ℂ)) := by ring
    rw [heq] at h
    exact h

#print axioms PreparedPoleBand_w.comparable_poleFree_bins

end Hilbert16.ScalarSubdivision
