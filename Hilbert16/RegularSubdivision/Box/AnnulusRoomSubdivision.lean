import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.RegularSubdivision.BoxRegularity
/-! # Finite physical annulus subdivisions from normalized analytic rooms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)
open Hilbert16.RegularSubdivision (RegAnn)

variable {d a n q : ℕ} {A : PolynomialFieldFamily d a}

theorem finite_factorRoom_subdivision_reg (P : ScalarIdentityPiece A)
    (ordinary : Space a → Space n) (X : ScalarProfiles a)
    (hstate : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hordinary : ∀ k, GloballySubanalyticOn P.region
      (fun x => ordinary (fun i => x (Fin.castAdd 2 i)) k))
    (hcoeff : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun i => x (Fin.castAdd 2 i))))
    (factors : Fin q → ScalarFactor a X.count)
    (hfactor : ∀ k, ∃ B : BoundedAnalyticField (n + X.count), ∃ center, ∃ radius : ℝ,
      ∃ hradius : 0 < radius, ∃ hroom : Metric.ball center (2 * radius) ⊆ B.domain,
        factors k = stateIndependentFactor B ordinary center radius hradius hroom)
    (hcover : ∀ x ∈ P.region,
      let p := fun i => x (Fin.castAdd 2 i)
      let Y := X.value p (P.coordinate x).1 (P.coordinate x).2
      ∃ k, complexify ((factors k).arguments p Y 0) ∈
        Metric.ball (factors k).center (factors k).radius) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, ∃ l : Fin q,
      (D.piece k).coordinate = P.coordinate ∧ (D.piece k).scalar = P.scalar ∧
        ∀ x ∈ (D.piece k).region,
          let p := fun i => x (Fin.castAdd 2 i)
          let Y := X.value p (P.coordinate x).1 (P.coordinate x).2
          complexify ((factors l).arguments p Y 0) ∈
            Metric.ball (factors l).center (factors l).radius := by
  classical
  choose B center radius hradius hroom hf using hfactor
  let arguments (x : Space (a + 2)) := Fin.append (ordinary (fun i => x (Fin.castAdd 2 i)))
    (X.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2)
  have hdef := scalarProfileArguments_definable P ordinary X hordinary hcoeff hstate
  have hcont (p : Space a) : ContinuousOn
      (fun z : Plane => arguments (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
    simpa only [arguments, Fin.append_left] using
      scalarProfileArguments_continuous P ordinary X hstate p
  have hcover' (x : Space (a + 2)) (hx : x ∈ P.region) :
      ∃ k, complexify (arguments x) ∈ Metric.ball (center k) (radius k) := by
    obtain ⟨k, hk⟩ := hcover x hx
    refine ⟨k, ?_⟩
    rw [hf k] at hk
    exact (stateIndependentFactor_room_iff (B k) ordinary (center k) (radius k)
      (hradius k) (hroom k) _ _).mp hk
  obtain ⟨D, hD⟩ := argumentRoomSubdivision P arguments hdef hcont center radius hradius hcover'
  refine ⟨D, fun k => ?_⟩
  obtain ⟨l, hl⟩ := hD k
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [hl]; rfl
  · rw [hl]; rfl
  · intro x hx
    rw [hl] at hx
    rw [hf l]
    exact (stateIndependentFactor_room_iff (B l) ordinary (center l) (radius l)
      (hradius l) (hroom l) _ _).mpr hx.2

end Hilbert16.ScalarSubdivision
