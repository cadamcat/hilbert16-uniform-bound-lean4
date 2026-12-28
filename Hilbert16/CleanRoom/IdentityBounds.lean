import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityLayout
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Power bounds for the empty list of changes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (X : Endpoint source)

def Powers.constant : Powers :=
  ⟨0, 0, fun _ => 0, fun _ => 0, 0, 0, fun _ => 0⟩

private theorem id_derivative_le_one {j : ℕ} (hj : 1 ≤ j) (x : Space n) :
    ‖iteratedFDeriv ℝ j (id : Space n → Space n) x‖ ≤ 1 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  rw [← norm_iteratedFDeriv_fderiv]
  have h : fderiv ℝ (id : Space n → Space n) = fun _ => ContinuousLinearMap.id ℝ (Space n) :=
    funext fun _ => fderiv_id
  rw [h]
  by_cases hl : l = 0
  · rw [hl, norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne hl]
    simp

private theorem id_invertible (x : Space n) :
    (fderiv ℝ (id : Space n → Space n) x).IsInvertible ∧
    ‖(fderiv ℝ (id : Space n → Space n) x).inverse‖ ≤ 1 := by
  have eq : fderiv ℝ (id : Space n → Space n) x =
      (ContinuousLinearEquiv.refl ℝ (Space n)).toContinuousLinearMap := fderiv_id
  rw [eq]
  refine ⟨⟨_,rfl⟩, ?_⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact ContinuousLinearMap.norm_id_le

def identityInverse (x : Space n) (r c : ℝ) (order : ℕ) :
    PowerInverse id x r c c 1 order 0 (fun _ => 0) 1 where
  inverse := id
  smooth := contDiffOn_id
  maps_to _ h := h
  right_inverse _ _ := rfl
  left_inverse _ _ _ := rfl
  injective := Set.injOn_id _
  correction := by intro y _; simp
  derivative_bound := by
    intro j hj _ y _
    simpa only [pow_zero, inv_one, mul_one] using id_derivative_le_one hj y

theorem Layout.regular_identity : (Layout.identity X).Regular := by
  refine ⟨Segment.identity_hits X, Segment.identity_noRestriction X,
    Segment.identity_valid X, rfl, Eventually.of_forall ?_⟩
  intro a
  rw [Layout.identity_square]
  exact (id_invertible _).1

/-- All the exponents may be chosen zero, including the exponents
of the inverse neighborhoods. The empty record map has zero jets.
Source: `05-elimination.tex:676–689`. -/
theorem Layout.identity_bounds (ρ : ℕ → ℝ) (k : ℕ) :
    (Layout.identity X).Bounds ρ k Powers.constant none := by
  obtain ⟨c, hc, room⟩ := Layout.identity_room X
  refine ⟨c, c, c, 1, hc, hc, hc, one_pos, ?_⟩
  filter_upwards [room] with a ha
  dsimp only [Powers.constant]
  simp only [Layout.identity_square, Layout.identity_output, pow_zero, mul_one, inv_one]
  have inv : PowerInverse ((identity X).square a) ((identity X).anchor a) (ρ a)
      (c * ρ a ^ 0) (c * ρ a ^ 0) 1 k 0 (fun _ => 0) 1 := by
    rw [identity_square]
    exact identityInverse _ _ _ _
  refine ⟨ha, ha, ?_, (id_invertible _).1, (id_invertible _).2, inv, ?_⟩
  · intro y _ j hj _
    refine ⟨id_derivative_le_one hj y, ?_⟩
    change ‖iteratedFDeriv ℝ j (fun _ : Space (X.n + 0) => (0 : Space 0)) y‖ ≤ 1
    rw [iteratedFDeriv_const_of_ne (Nat.ne_of_gt hj)]
    simp
  · intro p h
    contradiction

#print axioms identityInverse
#print axioms Layout.identity_bounds

end Hilbert16.CleanRoom
