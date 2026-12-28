import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.StateTerminalRooms
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.RegularRoomSubdivision
import Hilbert16.RegularSubdivision.RegularRooms
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StateScalarFactors
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
/-! # Actual terminal subdivisions on mixed argument-room unions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

/-- A finite family of nonvanishing or simple-root rooms gives an actual
open definable physical piece and a finite terminal subdivision of it.
Source: 09-subdivision.tex:365–401. -/
theorem terminalRoomSubdivision_reg {d a n : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (X : ScalarProfiles a) (hpure : ∀ j, X.statePower j = 0)
    (E : BoundedAnalyticField (n + X.count + 1)) {ε : ℝ}
    {count : ℕ} (rooms : Fin count → StateTerminalRoom_reg E ε)
    (ordinary : Space a → Space n)
    (hordinary : ∀ k, GloballySubanalyticOn P.region (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k))
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))))
    (amplitude : Space a → ℝ) (hamp : ∀ x ∈ P.region, 0 < amplitude (fun j => x (Fin.castAdd 2 j)))
    (power : ℚ)
    (hidentity : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      P.scalar p (P.coordinate x) = amplitude p * Real.rpow (P.coordinate x).1 (power : ℝ) *
        stateFieldValue E (ordinary p) (X.value p (P.coordinate x).1 1) (P.coordinate x).2) :
    ∃ S : ScalarIdentityPiece A,
      S.region = {x | x ∈ P.region ∧ ∃ k, complexify (terminalStateArguments P ordinary X x) ∈
        Metric.ball (rooms k).center (rooms k).radius} ∧
      S.coordinate = P.coordinate ∧ S.scalar = P.scalar ∧
      ∃ D : ScalarPieceSubdivision S, ∀ j, Hilbert16.RegularSubdivision.RegBox (D.piece j) ε := by
  obtain ⟨S, hS, hc, hs, D, hD⟩ := Hilbert16.RegularSubdivision.regularTerminalRoomSubdivision
    P X hpure E rooms ordinary hordinary hcoefficient amplitude hamp power hidentity
  exact ⟨S, hS, hc, hs, D, fun j => (hD j).elim fun N hN => ⟨N, hN.1⟩⟩

#print axioms terminalRoomSubdivision_reg

end Hilbert16.ScalarSubdivision
