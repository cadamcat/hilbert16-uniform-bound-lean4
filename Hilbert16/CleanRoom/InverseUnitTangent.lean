import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SchurColumn
import Hilbert16.CleanRoom.Segment
/-! # The entire input tangent at fixed physical output

The old free entries vanish. The physical and exogenous entries
are prescribed by the image column, so the only error relative to
the distinguished coordinate vector lies in the records.
Source: `05-elimination.tex:84–98,334–345,352–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (L : Layout C e r) {i : ℕ} {x : Space (X.n + e)}
  {δ : ℝ} {ξ : Fin e}

theorem residual_tangent (inside : x ∈ L.domain i) (hd : 0 ≤ δ)
    {v : Space (X.n + e)}
    (image : fderiv ℝ (L.square i) x v = Pi.single (Fin.natAdd X.n ξ) 1)
    (records : ‖fderiv ℝ (L.output i) x v‖ ≤ δ) :
    ‖L.tangent i x v - (Pi.single (L.exogenous ξ) 1 : Space (I.n + I.k))‖ ≤ δ := by
  have added : L.exogenous ξ ∉ range C.retention.position :=
    (L.added _).mp (.inr (mem_range_self ξ))
  have square (l : Fin (X.n + e)) :
      L.tangent i x v (L.squarePosition l) = (Pi.single (Fin.natAdd X.n ξ) 1 : Space (X.n + e)) l := by
    rw [← L.square_tangent inside, image]
  refine (pi_norm_le_iff_of_nonneg hd).mpr fun j => ?_
  rw [Pi.sub_apply]
  by_cases old : j ∈ range C.retention.position
  · have ne : j ≠ L.exogenous ξ := by rintro rfl; exact added old
    rw [Pi.single_eq_of_ne ne, sub_zero]
    obtain ⟨l, rfl⟩ := old
    induction l using Fin.addCases with
    | left l =>
      have h := square (Fin.castAdd e l)
      have neq : Fin.castAdd e l ≠ Fin.natAdd X.n ξ := by
        intro eq
        have hval := congrArg Fin.val eq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      rw [squarePosition, Fin.addCases_left, Pi.single_eq_of_ne neq] at h
      rw [Retention.position, Fin.addCases_left, h, norm_zero]
      exact hd
    | right l =>
      rw [Retention.position, Fin.addCases_right, L.free_tangent inside, norm_zero]
      exact hd
  rcases (L.added _).mpr old with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · have ne : L.records l ≠ L.exogenous ξ := fun eq =>
      disjoint_left.mp L.disjoint (mem_range_self l) ⟨ξ, eq.symm⟩
    rw [Pi.single_eq_of_ne ne, sub_zero, ← L.record_tangent inside]
    exact (norm_le_pi_norm _ _).trans records
  · have h := square (Fin.natAdd X.n l)
    rw [squarePosition, Fin.addCases_right, ← append_residual_unit, Fin.append_right] at h
    rw [h]
    by_cases same : l = ξ
    · rw [same, Pi.single_eq_same, Pi.single_eq_same, sub_self, norm_zero]
      exact hd
    rw [Pi.single_eq_of_ne same, Pi.single_eq_of_ne (L.exogenous.injective.ne same), sub_self, norm_zero]
    exact hd

theorem inverse_residual_tangent (inside : x ∈ L.domain i) (hd : 0 ≤ δ)
    (inv : (fderiv ℝ (L.square i) x).IsInvertible)
    (records : ‖fderiv ℝ (L.output i) x
      ((fderiv ℝ (L.square i) x).inverse (Pi.single (Fin.natAdd X.n ξ) 1))‖ ≤ δ)
    (u : ℝ) :
    ‖L.tangent i x ((fderiv ℝ (L.square i) x).inverse
      (u • (Pi.single (Fin.natAdd X.n ξ) 1 : Space (X.n + e)))) -
      u • (Pi.single (L.exogenous ξ) 1 : Space (I.n + I.k))‖ ≤ |u| * δ := by
  rw [map_smul, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (L.residual_tangent inside hd (inv.self_apply_inverse _) records) (abs_nonneg _)

#print axioms residual_tangent
#print axioms inverse_residual_tangent

end Hilbert16.CleanRoom.Layout
