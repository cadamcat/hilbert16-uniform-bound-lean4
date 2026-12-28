import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.ScalarChartRooms
/-! # State derivative of an annulus scalar

Proof sketch:
1. Fix `p` and `τ := (P.coordinate x).1`. The annulus identity `N.identity` holds at
   every region point. By `ScalarIdentityPiece.coordinate_image_mem_nhds` the chart
   image of the open fiber is a neighbourhood of `P.coordinate x`, so for `u` near
   `z := (P.coordinate x).2` the point `(τ, u)` is the chart image of a region point
   with the same parameters.
2. Hence the two functions of `u` agree eventually near `z`;
   conclude with `Filter.EventuallyEq.deriv_eq`. Model: the `heq` step in
   `Hilbert16/ResonantRedo/Pending/WeightedDerivativeBound.lean` (lines 231–250).
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The state derivative of the scalar of an annulus at an actual point is the
derivative of its monomial formula. -/
theorem annulus_scalar_deriv_eq {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    deriv (fun u => P.scalar (fun i => x (Fin.castAdd 2 i)) ((P.coordinate x).1, u))
        (P.coordinate x).2 =
      deriv (fun u => N.amplitude (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (P.coordinate x).1 (N.clockPower : ℝ) * u ^ N.statePower *
          N.factor.value (fun i => x (Fin.castAdd 2 i))
            (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 u) 0)
        (P.coordinate x).2 := by
  open Hilbert16.ScalarSubdivision in
  have heq : (fun u => P.scalar (fun i => x (Fin.castAdd 2 i)) ((P.coordinate x).1, u)) =ᶠ[𝓝 (P.coordinate x).2]
      (fun u => N.amplitude (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (P.coordinate x).1 (N.clockPower : ℝ) * u ^ N.statePower *
          N.factor.value (fun i => x (Fin.castAdd 2 i))
            (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 u) 0) := by
    let p : Space a := fun i => x (Fin.castAdd 2 i)
    let τ : ℝ := (P.coordinate x).1
    let z : ℝ := (P.coordinate x).2
    let w : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
    have hxrec : Fin.append p (planeCoordinates w) = x := physicalTuple_reconstruction x
    have hw : Fin.append p (planeCoordinates w) ∈ P.region := by rwa [hxrec]
    have hV := ScalarIdentityPiece.coordinate_image_mem_nhds P p w hw
    rw [hxrec] at hV
    have hcont : ContinuousAt (fun u : ℝ => (τ, u)) z :=
      continuousAt_const.prodMk continuousAt_id
    have hval : (fun u : ℝ => (τ, u)) z = P.coordinate x := Prod.ext rfl rfl
    have hnear : (fun u : ℝ => (τ, u)) ⁻¹'
        ((fun v : Plane => P.coordinate (Fin.append p (planeCoordinates v))) ''
          {v | Fin.append p (planeCoordinates v) ∈ P.region}) ∈ 𝓝 z :=
      hcont.preimage_mem_nhds (by rwa [← hval] at hV)
    filter_upwards [hnear] with u hu
    obtain ⟨w', hw', hcoord⟩ := hu
    let x' : Space (a + 2) := Fin.append p (planeCoordinates w')
    have hx' : x' ∈ P.region := hw'
    have hp' : (fun i : Fin a => x' (Fin.castAdd 2 i)) = p := by
      funext i
      simp [x', Fin.append_left]
    have hcoord' : P.coordinate x' = (τ, u) := hcoord
    have hτ' : (P.coordinate x').1 = τ := by rw [hcoord']
    have hz' : (P.coordinate x').2 = u := by rw [hcoord']
    have hid := N.identity x' hx'
    dsimp only at hid
    simp only [hp', hτ', hz'] at hid
    exact hid
  exact heq.deriv_eq

end Hilbert16.ResonantRedo
