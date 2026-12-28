import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.CenterSignSubdivision
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalClockBands
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.FullCriticalCandidateThresholds
import Hilbert16.ScalarSubdivision.FullMarginCriticalBranches
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
/-! # Finite physical subdivisions near full critical branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The later proximity cut retains dense coverage by open clock bands.
The center family itself is not restricted by that cut.
Source: 09-subdivision.tex:433–465,566–573. -/
theorem exists_nearGraphSubdivision (P : ScalarIdentityPiece A)
    {X : Set (Space (a + 1 + 1))} (G : FiniteAnalyticGraphs X) (η : ℝ)
    (hcover : ∀ x ∈ P.region, ∃ j, clockBasePoint P x ∈ G.base j ∧
      |G.function j (clockBasePoint P x) - (P.coordinate x).2| < η) :
    ∃ S : ScalarPieceSubdivision P, ∀ k, ∃ j : OpenGraphClockBand G,
      S.piece k = nearCenterClockPiece P (graphClockBandCenter G j) η := by
  classical
  let J := OpenGraphClockBand G
  letI : Fintype J := Fintype.ofFinite J
  let e := Fintype.equivFin J
  have hdense : ∀ p : Space a,
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
        ⋃ k : Fin (Fintype.card J), closure {z : Plane | Fin.append p (planeCoordinates z) ∈
          (nearCenterClockPiece P (graphClockBandCenter G (e.symm k)) η).region} := by
    intro p
    have hd := finiteAnalyticGraphBands_dense P G
      (fun j x => |G.function j (clockBasePoint P x) - (P.coordinate x).2| < η) hcover p
    apply hd.trans
    apply closure_minimal ?_ (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
    rintro z ⟨hz, j, hj, hnear⟩
    refine mem_iUnion.mpr ⟨e j, subset_closure ?_⟩
    change Fin.append p (planeCoordinates z) ∈
      (nearCenterClockPiece P (graphClockBandCenter G (e.symm (e j))) η).region
    rw [e.symm_apply_apply, nearCenterClockPiece_mem]
    exact ⟨hz, hj, by simpa only [graphClockBandCenter, abs_sub_comm] using hnear⟩
  exact ⟨{
    count := Fintype.card J
    piece k := nearCenterClockPiece P (graphClockBandCenter G (e.symm k)) η
    subset _ _ hx := hx.1.1
    dense := hdense }, fun k => ⟨e.symm k, rfl⟩⟩

variable {M q : ℕ} {P : ScalarIdentityPiece A} {R : RationalScalarData P M q} {ρ : ℝ}

/-- A fixed full family supplies finite nearby subdivisions of later
selected physical pieces by those same branches. The
parent physical coordinates and field remain exact on every new piece.
Source: 09-subdivision.tex:433–465,566–573. -/
theorem RationalDiskData.full_branch_near_subdivision_thresholds (D : RationalDiskData R ρ)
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
      ∃ S : ScalarPieceSubdivision Q, ∀ l, ∃ j : OpenGraphClockBand G,
        S.piece l = nearCenterClockPiece Q
          (D.fullCriticalBranch hN B hR k (half_pos hθ) G j).center η := by
  obtain ⟨r, δ, _, hδ, _, _, hroot⟩ :=
    D.full_candidates_root_thresholds hN B hinner k hθ G η hη
  refine ⟨δ, hδ, fun Q hsub hcoord hlarge hsmall => ?_⟩
  have hclock (x : Space (a + 2)) : clockBasePoint Q x = clockBasePoint P x := by
    simp only [clockBasePoint_eq, hcoord]
  have hcover : ∀ x ∈ Q.region, ∃ j, clockBasePoint Q x ∈ G.base j ∧
      |G.function j (clockBasePoint Q x) - (Q.coordinate x).2| < η := by
    intro x hx
    obtain ⟨j, hj, _, _, _, hclose, _, _⟩ := hroot x (hsub hx) (hlarge x hx) (hsmall x hx)
    exact ⟨j, by simpa only [hclock] using hj, by simpa only [hclock, hcoord] using hclose⟩
  obtain ⟨S, hS⟩ := exists_nearGraphSubdivision Q G η hcover
  refine ⟨S, fun l => ?_⟩
  obtain ⟨j, hj⟩ := hS l
  exact ⟨j, by simpa only [D.fullCriticalBranch_center] using hj⟩

#print axioms exists_nearGraphSubdivision
#print axioms RationalDiskData.full_branch_near_subdivision_thresholds

end Hilbert16.ScalarSubdivision
