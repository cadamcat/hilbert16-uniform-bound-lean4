import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CenterSignSubdivision
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockRationalDisks
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedRationalSubdivision
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ReclockedRationalData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
/-! # Fixed full preparations on actual signed critical pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a n m M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {C : RegularCriticalBranch P B n θ}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem FullCriticalPreparation.signedNear_base (F : FullCriticalPreparation C earlier)
    (Q : ScalarIdentityPiece A) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {x : Space (a + 2)} (hx : x ∈ (signedNearCenterPiece Q C.center η hσ).region) :
    clockBasePoint (signedNearCenterPiece Q C.center η hσ) x ∈
      {v ∈ C.center.base | v (Fin.last a) ≠ 0} := by
  rw [signedNearCenterPiece_clockBasePoint]
  have hb : clockBasePoint Q x ∈ C.center.base := hx.1.1.2
  exact ⟨hb, ne_of_gt (C.base_clock_positive hb)⟩

/-- The already fixed full preparation supplies finite open prepared
clock pieces on either signed child, with the exact rational disk on
each piece. The later displacement cutoff does not change any prepared
exponent or datum. Source: 09-subdivision.tex:433–470,566–573. -/
theorem FullCriticalPreparation.exists_signedPreparedSubdivision
    (F : FullCriticalPreparation C earlier) (Q : ScalarIdentityPiece A)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {Rs : RationalScalarData (signedNearCenterPiece Q C.center η hσ) M q} {ρ : ℝ}
    (Ds : RationalDiskData Rs ρ) (hbase : Ds.base = C.center.base)
    (hRs : Rs.DefinableOn Ds.base) :
    ∃ T : ScalarPieceSubdivision (signedNearCenterPiece Q C.center η hσ),
      ∀ l, ∃ j : OpenClockCell F.partition,
        T.piece l = preparedClockPiece (signedNearCenterPiece Q C.center η hσ)
          (F.partition.definableCell j.val) j.property (F.prepared j.val) ∧
        ∃ Rl : RationalScalarData (T.piece l) M q,
          ∃ Dl : RationalDiskData Rl ρ,
            Dl.base = previousClockBase (F.prepared j.val).center
              (F.prepared j.val).side ⁻¹' F.partition.cell j.val ∧
            Rl.DefinableOn Dl.base ∧
            ∀ x ∈ (T.piece l).region,
              0 < ((T.piece l).coordinate x).2 ∧ |((T.piece l).coordinate x).2| < η := by
  obtain ⟨T, hT⟩ := Ds.exists_preparedSubdivision F.partition F.prepared
    (fun _ hx => F.signedNear_base Q η hσ hx)
    (fun _ hv => hbase.symm ▸ hv.1) hRs
  refine ⟨T, fun l => ?_⟩
  obtain ⟨j, hj, Rl, Dl, hDl, hRl⟩ := hT l
  refine ⟨j, hj, Rl, Dl, hDl, hRl, ?_⟩
  rw [hj]
  intro x hx
  rw [preparedClockPiece_state]
  exact signedNearCenterPiece_state_bounds Q C.center η hσ hx.1

/-- Every Taylor coefficient, radius and earlier datum retains its
exact original full-branch preparation on the actual physical child.
Source: 09-subdivision.tex:433–470,566–573. -/
theorem FullCriticalPreparation.signedNear_representation
    (F : FullCriticalPreparation C earlier) (Q : ScalarIdentityPiece A)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (j : OpenClockCell F.partition)
    (i : Fin (n + 2 + (5 + m))) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion (signedNearCenterPiece Q C.center η hσ)
      (F.partition.cell j.val)) :
    let E := F.prepared j.val
    let p := fun k => x (Fin.castAdd 2 k)
    let τ := ((preparedClockPiece (signedNearCenterPiece Q C.center η hσ)
      (F.partition.definableCell j.val) j.property E).coordinate x).1
    C.preparationData earlier i (clockBasePoint Q x) =
      E.coefficient i p * Real.rpow τ (E.exponent i : ℝ) *
        E.unit i (fun k => E.argumentCoefficient k p * Real.rpow τ (E.argumentExponent k : ℝ)) := by
  have h := preparedClockPiece_representation (signedNearCenterPiece Q C.center η hσ)
    (F.partition.definableCell j.val) j.property (F.prepared j.val) i x hx
  rwa [signedNearCenterPiece_clockBasePoint] at h

#print axioms FullCriticalPreparation.signedNear_base
#print axioms FullCriticalPreparation.exists_signedPreparedSubdivision
#print axioms FullCriticalPreparation.signedNear_representation

end Hilbert16.ScalarSubdivision
