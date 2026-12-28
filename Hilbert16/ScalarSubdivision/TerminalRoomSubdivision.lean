import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StateScalarFactors
import Hilbert16.ScalarSubdivision.StateTerminalRooms
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
/-! # Actual terminal subdivisions on mixed argument-room unions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

/-- A finite family of nonvanishing or simple-root rooms gives an actual
open definable physical piece and a finite terminal subdivision of it.
Source: 09-subdivision.tex:365–401. -/
theorem terminalRoomSubdivision {d a n : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (X : ScalarProfiles a) (hpure : ∀ j, X.statePower j = 0)
    (E : BoundedAnalyticField (n + X.count + 1)) {ε : ℝ}
    {count : ℕ} (rooms : Fin count → StateTerminalRoom E ε)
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
      ∃ D : ScalarPieceSubdivision S, ∀ j, Nonempty (TerminalBoxForm (D.piece j) ε) := by
  let arguments := terminalStateArguments P ordinary X
  have hdef := terminalStateArguments_definable P ordinary X hordinary hcoefficient
  have hcont := terminalStateArguments_fiber_continuous P ordinary X
  let piece (k : Fin count) := argumentRoomPiece P arguments hdef hcont
    (rooms k).center (rooms k).radius (rooms k).radius_positive
  let U := {x | ∃ k, x ∈ (piece k).region}
  have hsub : U ⊆ P.region := by
    rintro x ⟨k, hk⟩
    exact hk.1
  have hU : Preparation.GloballySubanalytic U :=
    globallySubanalytic_exists_fin (fun k => (piece k).region) (fun k => (piece k).region_definable)
  have hopen (p : Space a) : IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U} := by
    change IsOpen {z : Plane | ∃ k, Fin.append p (planeCoordinates z) ∈ (piece k).region}
    simp only [ofPred_exists]
    exact isOpen_iUnion (fun k => (piece k).region_fiber_open p)
  let S := restrictScalarPiece P U hsub hopen hU
  let D : ScalarPieceSubdivision S := {
    count := count
    piece := piece
    subset := fun k x hx => ⟨k, hx⟩
    dense := by
      intro p z hz
      obtain ⟨k, hk⟩ := hz
      exact mem_iUnion.mpr ⟨k, subset_closure hk⟩ }
  refine ⟨S, ?_, rfl, rfl, D, ?_⟩
  · ext x
    constructor
    · rintro ⟨k, hx⟩
      exact ⟨hx.1, k, hx.2⟩
    · rintro ⟨hx, k, hk⟩
      exact ⟨k, hx, hk⟩
  · intro k
    refine ⟨{
      profiles := X
      pure_time := hpure
      factor := stateDependentFactor E ordinary (rooms k).center (rooms k).radius
        (rooms k).radius_positive (rooms k).larger_room
      amplitude := amplitude
      amplitude_positive := fun x hx => hamp x hx.1
      clockPower := power
      profile_small := ?_
      room := fun x hx => hx.2
      identity := fun x hx => hidentity x hx.1
      alternative := ?_ }⟩
    · intro x hx j
      exact (rooms k).profile_small _ _ _ hx.2 j
    · rcases (rooms k).alternative with ⟨c, hc, hm⟩ | ⟨root, c, hc, hroot, η, hη, hnear⟩
      · exact Or.inl ⟨c, hc, fun x hx => hm _ _ _ hx.2⟩
      · refine Or.inr ⟨fun p Y => root (ordinary p) Y, c, hc, ?_, ?_⟩
        · intro x hx
          exact hroot _ _ _ hx.2
        · refine ⟨η, hη, ?_⟩
          intro x hx
          dsimp only
          intro Y hY
          exact hnear (ordinary (fun j => x (Fin.castAdd 2 j)))
            (X.value (fun j => x (Fin.castAdd 2 j)) ((D.piece k).coordinate x).1 1)
            ((D.piece k).coordinate x).2 Y hx.2 hY

#print axioms terminalRoomSubdivision

end Hilbert16.ScalarSubdivision
