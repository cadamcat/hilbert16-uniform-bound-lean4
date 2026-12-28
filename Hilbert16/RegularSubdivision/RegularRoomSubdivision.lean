import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.RegularRooms
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StateScalarFactors
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
/-! # Terminal subdivisions on regular argument rooms

The terminal boxes produced from regular rooms keep, in the simple-root
branch, the state room of the root: the real state window between the root
and the actual state lies in the factor ball and keeps half the derivative
margin. Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A terminal box whose alternative is a nonvanishing lower bound, or a
simple root that also has its state room. This is `TerminalBoxForm.Regular`
without the definability of the parameter data.
Source: 09-subdivision.tex:365–401. -/
def BoxStateRegular {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
    c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      (P.coordinate x).2|) ∨
  (∃ (root : Space a → Space N.profiles.count → ℝ) (c : ℝ), 0 < c ∧
    (∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
      c ≤ |deriv (N.factor.value p X) (root p X)| ∧
      |(P.coordinate x).2 - root p X| < ε ∧
      N.factor.value p 0 (root p 0) = 0 ∧ c ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
    ScalarRootProfileRoom P N.profiles N.factor root c ∧
    N.RootStateRoom root c)

/-- A finite family of regular rooms gives an actual open definable physical
piece and a finite subdivision into terminal boxes with state rooms.
Source: 09-subdivision.tex:365–401. -/
theorem regularTerminalRoomSubdivision {n : ℕ}
    (P : ScalarIdentityPiece A) (X : ScalarProfiles a) (hpure : ∀ j, X.statePower j = 0)
    (E : BoundedAnalyticField (n + X.count + 1)) {ε : ℝ}
    {count : ℕ} (rooms : Fin count → RegularStateTerminalRoom E ε)
    (ordinary : Space a → Space n)
    (hordinary : ∀ k, GloballySubanalyticOn P.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k))
    (hcoefficient : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))))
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
      ∃ D : ScalarPieceSubdivision S, ∀ j, ∃ N : TerminalBoxForm (D.piece j) ε,
        BoxStateRegular N ∧ N.profiles = X ∧ N.clockPower = power := by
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
    have hpos : 0 < (rooms k).factorRadius :=
      (rooms k).radius_positive.trans_le (rooms k).radius_le
    have hball : Metric.ball (rooms k).center (rooms k).radius ⊆
        Metric.ball (rooms k).center (rooms k).factorRadius :=
      Metric.ball_subset_ball (rooms k).radius_le
    refine ⟨{
      profiles := X
      pure_time := hpure
      factor := stateDependentFactor E ordinary (rooms k).center (rooms k).factorRadius
        hpos (rooms k).larger_room
      amplitude := amplitude
      amplitude_positive := fun x hx => hamp x hx.1
      clockPower := power
      profile_small := ?_
      room := fun x hx => hball hx.2
      identity := fun x hx => hidentity x hx.1
      alternative := ?_ }, ?_, rfl, rfl⟩
    · intro x hx j
      exact (rooms k).profile_small _ _ _ hx.2 j
    · rcases (rooms k).alternative with ⟨c, hc, hm⟩ | ⟨root, c, hc, hroot, ⟨η, hη, hnear⟩, -⟩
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
    · rcases (rooms k).alternative with ⟨c, hc, hm⟩ | ⟨root, c, hc, hroot, ⟨η, hη, hnear⟩, hstate⟩
      · exact Or.inl ⟨c, hc, fun x hx => hm _ _ _ hx.2⟩
      · refine Or.inr ⟨fun p Y => root (ordinary p) Y, c, hc, ?_, ?_, ?_⟩
        · intro x hx
          exact hroot _ _ _ hx.2
        · refine ⟨η, hη, ?_⟩
          intro x hx
          dsimp only
          intro Y hY
          exact hnear (ordinary (fun j => x (Fin.castAdd 2 j)))
            (X.value (fun j => x (Fin.castAdd 2 j)) ((D.piece k).coordinate x).1 1)
            ((D.piece k).coordinate x).2 Y hx.2 hY
        · intro x hx
          dsimp only
          intro w hw
          exact hstate _ _ _ hx.2 w hw

end Hilbert16.RegularSubdivision
