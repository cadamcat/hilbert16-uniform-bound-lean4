import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedStateBinCenters
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RecenteredRationalDisks
import Hilbert16.ScalarSubdivision.RecenteredUniformBoxes
import Hilbert16.ScalarSubdivision.StateBins
/-! # Finite physical rational boxes with uniform extra state room -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- A finite subdivision retains the actual rational disk and box data.
Its physical states occupy only one quarter of their common radius, so
nearby critical centers have room before the next translation.
Source: 09-subdivision.tex:345–347,365–408. -/
theorem RationalDiskData.finite_inner_room_subdivision (D : RationalDiskData R ρ)
    (B : UniformBoxForm P) :
    ∃ r : ℝ, 0 < r ∧ ∃ S : ScalarPieceSubdivision P,
      (∀ x ∈ P.region, ∃ k, x ∈ (S.piece k).region) ∧
      ∀ k, ∃ Rk : RationalScalarData (S.piece k) M q,
        ∃ Dk : RationalDiskData Rk r, ∃ Bk : UniformBoxForm (S.piece k),
          Dk.base = D.base ∧ Bk.radius = r ∧ Bk.order = B.order ∧
          Bk.scale = B.scale ∧ Bk.constant = B.constant ∧
          (∀ x ∈ (S.piece k).region, |((S.piece k).coordinate x).2| < r / 4) ∧
          (∀ U : Set (Space (a + 1)), GloballySubanalytic U → R.DefinableOn U →
            Rk.DefinableOn U) ∧
          ((∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0) →
            ∀ x ∈ (S.piece k).region, Rk.numerator (clockBasePoint (S.piece k) x) ≠ 0) := by
  let μ := min ρ B.radius
  have hμ : 0 < μ := lt_min D.radius_positive B.radius_positive
  have hμρ : μ ≤ ρ := min_le_left _ _
  have hμB : μ ≤ B.radius := min_le_right _ _
  obtain ⟨n, c, hc, hcover⟩ := exists_bounded_real_bins (-μ) μ
    (show 0 < μ / 16 by positivity)
  have hcabs (k : Fin n) : |c k| ≤ μ := abs_le.mpr (hc k)
  have hstates (x : Space (a + 2)) (hx : x ∈ P.region) : (P.coordinate x).2 ∈ Icc (-μ) μ := by
    have hu : |(P.coordinate x).2| < μ := lt_min (D.state_small x hx) (B.estimates x hx).1
    exact ⟨(abs_lt.mp hu).1.le, (abs_lt.mp hu).2.le⟩
  have hphysical : ∀ x ∈ P.region, ∃ k, |(P.coordinate x).2 - c k| < μ / 16 :=
    fun x hx => hcover _ (hstates x hx)
  let S := centeredStateBins P c (μ / 16) hphysical
  refine ⟨μ / 4, by positivity, S, ?_, fun k => ?_⟩
  · exact fun x hx => centeredStateBins_cover P c (μ / 16) hphysical hx
  · have hr : 0 < μ / 4 := by positivity
    have hδ : μ / 16 ≤ μ / 4 := by linarith
    have hroomD : |c k| + 2 * (μ / 4) ≤ 2 * ρ := by linarith [hcabs k]
    have hroomB : |c k| + 2 * (μ / 4) ≤ 2 * B.radius := by linarith [hcabs k]
    refine ⟨R.centeredBin (c k) (μ / 16), D.centeredBin (c k) (μ / 16) hr hδ hroomD,
      UniformBoxForm.centeredBin B (c k) (μ / 16) hr hδ hroomB,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro x hx
      change |((centeredStateBinPiece P (c k) (μ / 16)).coordinate x).2| < (μ / 4) / 4
      linarith [centeredStateBinPiece_state_small P (c k) (μ / 16) hx]
    · exact fun U hU hR => R.centeredBin_definable hU hR _ _
    · exact fun hN x hx => R.centeredBin_numerator_ne hN _ _ hx

#print axioms RationalDiskData.finite_inner_room_subdivision

end Hilbert16.ScalarSubdivision
