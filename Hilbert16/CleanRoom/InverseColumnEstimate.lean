import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InverseUnitTangent
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The complement of one column of the inverse

Subtract the fixed-physical response to the given residual. Its
record error is bounded by the residual size times the distinguished
inverse-record estimate. The rest is estimated with the bounded
first derivative of the center input map.
Source: `05-elimination.tex:334–345,352–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (L : Layout C e r) {i : ℕ} {x : Space (X.n + e)}
  {δ B : ℝ} {ξ : Fin e}

theorem square_tangent_extra (inside : x ∈ L.domain i) (v : Space (X.n + e)) (ξ : Fin e) :
    fderiv ℝ (L.square i) x v (Fin.natAdd X.n ξ) = v (Fin.natAdd X.n ξ) := by
  let l := (ContinuousLinearMap.proj (Fin.natAdd X.n ξ) : Space (X.n + e) →L[ℝ] ℝ)
  have read : l ∘ L.square i = l := by
    funext z
    change L.square i z (Fin.natAdd X.n ξ) = z (Fin.natAdd X.n ξ)
    rw [Layout.square, Fin.append_right]
    rfl
  have der := l.hasFDerivAt.comp x (L.square_differentiable inside).hasFDerivAt
  rw [read] at der
  exact DFunLike.congr_fun (der.unique l.hasFDerivAt) v

theorem inverse_column_estimate (inside : x ∈ L.domain i) (hd : 0 ≤ δ)
    (inv : (fderiv ℝ (L.square i) x).IsInvertible) (bound : ‖L.tangent i x‖ ≤ B)
    (records : ‖fderiv ℝ (L.output i) x
      ((fderiv ℝ (L.square i) x).inverse (Pi.single (Fin.natAdd X.n ξ) 1))‖ ≤ δ)
    (v : Space (X.n + e)) (u : ℝ) :
    ‖L.tangent i x v - u • (Pi.single (L.exogenous ξ) 1 : Space (I.n + I.k))‖ ≤
      B * ‖v - (fderiv ℝ (L.square i) x).inverse
        (u • (Pi.single (Fin.natAdd X.n ξ) 1 : Space (X.n + e)))‖ + |u| * δ := by
  let z := (fderiv ℝ (L.square i) x).inverse (u • (Pi.single (Fin.natAdd X.n ξ) 1 : Space (X.n + e)))
  have triangle := dist_triangle (L.tangent i x v) (L.tangent i x z)
    (u • (Pi.single (L.exogenous ξ) 1 : Space (I.n + I.k)))
  simp only [dist_eq_norm] at triangle
  refine triangle.trans (add_le_add ?_ (L.inverse_residual_tangent inside hd inv records u))
  rw [← map_sub]
  exact ((L.tangent i x).le_opNorm _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

#print axioms square_tangent_extra
#print axioms inverse_column_estimate

end Hilbert16.CleanRoom.Layout
