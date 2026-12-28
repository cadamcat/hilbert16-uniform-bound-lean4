import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalClockBands
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.FullMarginCriticalBranches
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearCriticalSubdivision
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
/-! # Finite signed physical refinements near a fixed critical family -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The full graph family is unchanged when the later near-center pieces
are split into their two signed translations. Density retains both the
center graphs and all old physical frontiers.
Source: 09-subdivision.tex:472–474,543–555,566–573. -/
theorem ScalarPieceSubdivision.exists_signedNear_refinement_reg (S : ScalarPieceSubdivision P)
    {X : Set (Space (a + 1 + 1))} (G : FiniteAnalyticGraphs X) (η : ℝ)
    (hS : ∀ k, ∃ j : OpenGraphClockBand G,
      S.piece k = nearCenterClockPiece P (graphClockBandCenter G j) η) :
    ∃ T : ScalarPieceSubdivision P, ∀ l, ∃ j : OpenGraphClockBand G,
      ∃ σ : ℝ, ∃ hσ : σ = 1 ∨ σ = -1,
        T.piece l = signedNearCenterPiece P (graphClockBandCenter G j) η hσ := by
  classical
  have hchildren (k : Fin S.count) : ∃ E : ScalarPieceSubdivision (S.piece k),
      ∀ l, ∃ j : OpenGraphClockBand G, ∃ σ : ℝ, ∃ hσ : σ = 1 ∨ σ = -1,
        E.piece l = signedNearCenterPiece P (graphClockBandCenter G j) η hσ := by
    obtain ⟨j, hj⟩ := hS k
    rw [hj]
    refine ⟨nearCenterSignSubdivision P (graphClockBandCenter G j) η, fun l => ?_⟩
    fin_cases l
    · exact ⟨j, -1, Or.inr rfl, rfl⟩
    · exact ⟨j, 1, Or.inl rfl, rfl⟩
  choose E hE using hchildren
  obtain ⟨T, hT⟩ := S.exists_compose_reg E
  refine ⟨T, fun l => ?_⟩
  obtain ⟨k, v, hv⟩ := hT l
  rw [hv]
  exact hE k v

variable {M q : ℕ} {R : RationalScalarData P M q} {ρ : ℝ}

/-- The finite full branch family precedes all later lower-jet and
displacement thresholds, including the signed physical subdivision.
Source: 09-subdivision.tex:433–474,566–573. -/
theorem RationalDiskData.full_branch_signed_subdivision_thresholds_reg (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P))
    (hinner : ∀ x ∈ P.region, |(P.coordinate x).2| ≤ min ρ B.radius / 2)
    (k : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (G : FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k (θ / 2)))
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q : ScalarIdentityPiece A,
      Q.region ⊆ P.region → Q.coordinate = P.coordinate →
      (∀ x ∈ Q.region,
        θ * B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ≤
          ‖iteratedDeriv (k + 1) (B.extension (fun j => x (Fin.castAdd 2 j))
            (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖) →
      (∀ x ∈ Q.region,
        ‖iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
          (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ <
            δ * B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1) →
      ∃ T : ScalarPieceSubdivision Q, ∀ l, ∃ j : OpenGraphClockBand G,
        ∃ σ : ℝ, ∃ hσ : σ = 1 ∨ σ = -1,
          T.piece l = signedNearCenterPiece Q
            (D.fullCriticalBranch hN B hR k (half_pos hθ) G j).center η hσ := by
  obtain ⟨δ, hδ, hnear⟩ :=
    D.full_branch_near_subdivision_thresholds hN B hR hinner k hθ G η hη
  refine ⟨δ, hδ, fun Q hsub hcoord hlarge hsmall => ?_⟩
  obtain ⟨S, hS⟩ := hnear Q hsub hcoord hlarge hsmall
  have hSG : ∀ l, ∃ j : OpenGraphClockBand G,
      S.piece l = nearCenterClockPiece Q (graphClockBandCenter G j) η := by
    intro l
    obtain ⟨j, hj⟩ := hS l
    exact ⟨j, by simpa only [D.fullCriticalBranch_center] using hj⟩
  obtain ⟨T, hT⟩ := S.exists_signedNear_refinement_reg G η hSG
  refine ⟨T, fun l => ?_⟩
  obtain ⟨j, σ, hσ, hj⟩ := hT l
  exact ⟨j, σ, hσ, by simpa only [D.fullCriticalBranch_center] using hj⟩

#print axioms ScalarPieceSubdivision.exists_signedNear_refinement_reg
#print axioms RationalDiskData.full_branch_signed_subdivision_thresholds_reg

end Hilbert16.ScalarSubdivision
