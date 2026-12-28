import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.FullMarginCriticalBranches
import Hilbert16.ScalarSubdivision.MarginCriticalRootGraphs
import Hilbert16.ScalarSubdivision.NormalizedCriticalCandidates
import Hilbert16.ScalarSubdivision.RationalBoxRealRoom
import Hilbert16.ScalarSubdivision.RationalCriticalRootGraphs
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
import Hilbert16.ScalarSubdivision.UniformCriticalRoots
/-! # Nearby roots on the full family with actual box margins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

theorem RationalDiskData.full_candidate_of_box_root (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (k : ℕ) {θ : ℝ} (hθ : 0 < θ)
    {x : Space (a + 2)} (hx : x ∈ P.region) {c : ℝ} (hc : |c| < min ρ B.radius)
    (hzero : iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1) (c : ℂ) = 0)
    (hmargin : θ * B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ≤
      ‖iteratedDeriv (k + 1) (B.extension (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1) (c : ℂ)‖) :
    Fin.snoc (clockBasePoint P x) c ∈ D.fullCriticalRootSet hN B k θ := by
  have hr : 0 < min ρ B.radius := lt_min D.radius_positive B.radius_positive
  have hc2 : |c| < 2 * min ρ B.radius := by linarith
  have hcB : |c| < 2 * B.radius := hc2.trans_le (by nlinarith [min_le_right ρ B.radius])
  have hscale := (D.normalizedData hN).scale_positive x hx
  have hzeroReal : boxRealJet B k (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 c = 0 := by
    simpa only [boxRealJet, Complex.zero_re] using congrArg Complex.re hzero
  rw [← boxRealJet_abs_eq_norm B hx (k + 1) hcB,
    D.normalized_boxRealJet_eq_on_room hN B hx hc2 (k + 1)] at hmargin
  apply (marginCriticalRootSet_mem_iff _ _ _ _ _ _ _ _ _).mpr
  refine ⟨(rationalCriticalRootSet_mem_iff _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩, hc, ?_⟩
  · simpa only [clockBasePoint_eq] using scalarClockDomain_actual P hx
  · exact D.normalizedData_real_denominator_ne hN (D.base_actual x hx)
      (hc2.trans_le (by nlinarith [min_le_left ρ B.radius]))
  · rw [D.normalized_boxRealJet_eq_on_room hN B hx hc2 k] at hzeroReal
    exact (mul_eq_zero.mp hzeroReal).resolve_left (ne_of_gt hscale)
  · intro h
    rw [h, mul_zero, abs_zero] at hmargin
    exact (not_le_of_gt (mul_pos hθ (B.scale_positive x hx))) hmargin
  · simpa only [clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last] using
      (mul_le_mul_of_nonneg_left (scalarBoxScale_comparison P B hx).1 hθ.le).trans hmargin

/-- The full margin family precedes all lower thresholds and tracking
tolerances. Every selected nearby root belongs to this same family.
Source: 09-subdivision.tex:403–465. -/
theorem RationalDiskData.full_candidates_root_thresholds (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P)
    (hinner : ∀ x ∈ P.region, |(P.coordinate x).2| ≤ min ρ B.radius / 2)
    (k : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (G : FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k (θ / 2)))
    (η : ℝ) (hη : 0 < η) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ r ≤ B.radius / 2 ∧ r < η ∧
      ∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let τ := (P.coordinate x).1
        let u := (P.coordinate x).2
        let L := B.scale p τ
        θ * L ≤ ‖iteratedDeriv (k + 1) (B.extension p τ) (u : ℂ)‖ →
        ‖iteratedDeriv k (B.extension p τ) (u : ℂ)‖ < δ * L →
        ∃ j, clockBasePoint P x ∈ G.base j ∧
          let c := G.function j (clockBasePoint P x)
          c ∈ Ioo (u - r) (u + r) ∧
          iteratedDeriv k (B.extension p τ) (c : ℂ) = 0 ∧
          θ * L / 2 ≤ ‖iteratedDeriv (k + 1) (B.extension p τ) (c : ℂ)‖ ∧
          |c - u| < η ∧ |c| < min ρ B.radius ∧
          ∀ w ∈ Icc (u - r) (u + r),
            iteratedDeriv k (B.extension p τ) (w : ℂ) = 0 → w = c := by
  let μ := min η (min ρ B.radius / 2)
  have hμ : 0 < μ := lt_min hη (half_pos (lt_min D.radius_positive B.radius_positive))
  obtain ⟨r, δ, hr, hδ, hrB, hrμ, hroot⟩ :=
    UniformBoxForm.critical_root_thresholds B k θ μ hθ hμ
  refine ⟨r, δ, hr, hδ, hrB, hrμ.trans_le (min_le_left _ _), ?_⟩
  intro x hx
  dsimp only
  intro hlarge hsmall
  obtain ⟨c, hc, hzero, hmargin, hclose, hunique⟩ := hroot x hx hlarge hsmall
  have htri : |c| ≤ |c - (P.coordinate x).2| + |(P.coordinate x).2| := by
    simpa only [sub_add_cancel] using abs_add_le (c - (P.coordinate x).2) (P.coordinate x).2
  have hcroom : |c| < min ρ B.radius := by
    have hm : μ ≤ min ρ B.radius / 2 := min_le_right _ _
    linarith [hinner x hx]
  have hmem := D.full_candidate_of_box_root hN B k (half_pos hθ) hx hcroom hzero
    (show (θ / 2) * B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ≤ _ by
      nlinarith [hmargin])
  obtain ⟨j, hj, hgraph⟩ := (G.covers _ _).mp hmem
  refine ⟨j, hj, ?_⟩
  rw [← hgraph]
  exact ⟨hc, hzero, hmargin, hclose.trans_le (min_le_left _ _), hcroom, hunique⟩

#print axioms RationalDiskData.full_candidate_of_box_root
#print axioms RationalDiskData.full_candidates_root_thresholds

end Hilbert16.ScalarSubdivision
