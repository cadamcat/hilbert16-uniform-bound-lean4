import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InverseColumnEstimate
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PromotionAssembly
import Hilbert16.CleanRoom.PromotionTangent
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
/-! # The record contribution to the promoted tangent

Remove the distinguished input in the ambient chart. The
transverse reading is a physical output. In each other coordinate
the error is the sum of the differentiated comparison and the
center error after removing its distinguished inverse column.
Source: `05-elimination.tex:319–345,352–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C (e + 1) r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e (r + 1)} {ξ : Fin (e + 1)}
  {i t : ℕ} {x : Space (X.n + e)} {y : Space (Y.n + (e + 1))}
  {δ ε B : ℝ}

theorem promoted_column_size (there : y ∈ L.domain t) (v : Space (X.n + e)) :
    |fderiv ℝ (L.square t) y (R.promotionInput ξ v) (Fin.natAdd Y.n ξ)| ≤ ‖v‖ := by
  rw [L.square_tangent_extra there, ← Real.norm_eq_abs]
  exact norm_le_pi_norm v (R.promotionPosition ξ (Fin.natAdd Y.n ξ))

theorem promotion_record_tangent (retain : V.retention = R.retention)
    (inside : x ∈ M.domain i) (there : y ∈ L.domain t)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (hB : 0 ≤ B)
    (inv : (fderiv ℝ (L.square t) y).IsInvertible) (bound : ‖L.tangent t y‖ ≤ B)
    (records : ‖fderiv ℝ (L.output t) y
      ((fderiv ℝ (L.square t) y).inverse (Pi.single (Fin.natAdd Y.n ξ) 1))‖ ≤ ε)
    (near : ∀ v j, |M.tangent i x v (R.ambientSlot j) -
      L.tangent t y (R.promotionInput ξ v) j| ≤ δ * ‖v‖) (v : Space (X.n + e)) :
    let b := R.promotionInput ξ v
    let g := fderiv ℝ (L.square t) y
    let u := g b (Fin.natAdd Y.n ξ)
    ‖M.tangent i x v - u • (Pi.single (R.ambientSlot (L.exogenous ξ)) 1 : Space (I.n + I.k))‖ ≤
      ‖fderiv ℝ (M.square i) x v‖ + B *
        ‖b - g.inverse (u • (Pi.single (Fin.natAdd Y.n ξ) 1 : Space (Y.n + (e + 1))))‖ +
      (δ + ε) * ‖v‖ := by
  intro b g u
  have small : |u| ≤ ‖v‖ := promoted_column_size (R := R) (ξ := ξ) there v
  have estimate := L.inverse_column_estimate there he inv bound records b u
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply, Pi.smul_apply]
  rcases R.augmented.cases_index j with rfl | ⟨l, rfl⟩
  · have ne : R.augmented.transverseIndex ≠ R.ambientSlot (L.exogenous ξ) :=
      (R.augmented.ne_transverse _).symm
    rw [Pi.single_eq_of_ne ne, smul_zero, sub_zero]
    have pos : M.squarePosition (Fin.castAdd e (Fin.cast R.center.1.symm (Fin.last Y.n))) =
        R.augmented.transverseIndex := by
      rw [Layout.squarePosition, Fin.addCases_left, retain]
      exact Fin.ext R.transverse_input
    have read := M.square_tangent inside v (Fin.castAdd e (Fin.cast R.center.1.symm (Fin.last Y.n)))
    rw [pos] at read
    rw [← read]
    exact (norm_le_pi_norm _ _).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  · have pos : (Pi.single (R.ambientSlot (L.exogenous ξ)) 1 : Space (I.n + I.k))
          (R.ambientSlot l) = (Pi.single (L.exogenous ξ) 1 : Space (J.n + J.k)) l := by
      by_cases hl : l = L.exogenous ξ
      · simp [hl]
      rw [Pi.single_eq_of_ne (R.ambientSlot_injective.ne hl), Pi.single_eq_of_ne hl]
    change ‖M.tangent i x v (R.ambientSlot l) - u •
      (Pi.single (R.ambientSlot (L.exogenous ξ)) 1 : Space (I.n + I.k)) (R.ambientSlot l)‖ ≤ _
    rw [pos]
    have old := (norm_le_pi_norm _ l).trans estimate
    rw [Pi.sub_apply, Pi.smul_apply] at old
    have tri := dist_triangle (M.tangent i x v (R.ambientSlot l)) (L.tangent t y b l)
      (u • (Pi.single (L.exogenous ξ) 1 : Space (J.n + J.k)) l)
    simp only [dist_eq_norm] at tri
    have close : ‖M.tangent i x v (R.ambientSlot l) - L.tangent t y b l‖ ≤ δ * ‖v‖ := by
      rw [Real.norm_eq_abs]
      exact near v l
    refine tri.trans ((add_le_add close old).trans ?_)
    change δ * ‖v‖ + (B * ‖b - g.inverse (u • (Pi.single (Fin.natAdd Y.n ξ) 1 : Space (Y.n + (e + 1))))‖ +
      |u| * ε) ≤ _
    linarith [mul_le_mul_of_nonneg_right small he, norm_nonneg (fderiv ℝ (M.square i) x v)]

#print axioms promoted_column_size
#print axioms promotion_record_tangent

end Hilbert16.CleanRoom.LiftRequest
