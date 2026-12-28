import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionAssembly
import Hilbert16.CleanRoom.PromotionPermutation
import Hilbert16.CleanRoom.PromotionSlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TangentAtAnchor
/-! # The common lower and record derivatives of a promotion

Compare the input maps on their actual independent variables.
The new active coordinate occupies the old residual position
when the center map is differentiated.
Source: `05-elimination.tex:319–345,352–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw accuracy budget cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C (e + 1) r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e (r + 1)}
  {proj : CommonInputs J I 1} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ}
  {ρ : ℕ → ℝ} {γ : Fin cnt → Space D.m} {ξ : Fin (e + 1)}

theorem compared.promotion_tangent
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time ρ pw budget γ)
    (zero : R.mode.fresh = 0) (perm : M.perm = promotionOrder zero p ξ)
    (hits : C.Hits) (le : 1 + accuracy ≤ budget) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, ∀ v j,
      |M.tangent i (M.anchor i) v (R.ambientSlot j) -
        L.tangent (time i) (L.anchor (time i)) (R.promotionInput ξ v) j| ≤
          K * V.hitScale ρ i ^ accuracy * ‖v‖ := by
  have keep := row.2.2.2.2.1
  exact row.tangent_at_projection (R.promotionInput ξ)
    (R.promotion_assemble ξ zero keep perm row.2.1 row.2.2.2.1)
    (row.final_anchor.mono fun _ ha => R.promotionInput_anchor ξ zero keep perm ha) hits le

theorem promotion_square_position (retain : V.retention = R.retention)
    (extra : M.exogenous = R.promotionExtras ξ) (j : Fin (Y.n + (e + 1)))
    (other : j ≠ Fin.natAdd Y.n ξ) :
    M.squarePosition (R.promotionPosition ξ j) = R.ambientSlot (L.squarePosition j) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Layout.squarePosition, promotionPosition, Fin.append_left,
      Fin.addCases_left, ambientSlot, retain]
    exact congrArg (Fin.castAdd I.k) (Fin.ext (R.lower_inputs j))
  | right j =>
    rcases Fin.eq_self_or_eq_succAbove ξ j with rfl | ⟨l, rfl⟩
    · exact (other rfl).elim
    · rw [promotionPosition, Fin.append_right, Fin.insertNth_apply_succAbove,
        Layout.squarePosition, Fin.addCases_right, extra, Layout.squarePosition, Fin.addCases_right]
      rfl

theorem promotion_lower_tangent (retain : V.retention = R.retention)
    (extra : M.exogenous = R.promotionExtras ξ)
    {i t : ℕ} {x : Space (X.n + e)} {y : Space (Y.n + (e + 1))}
    (inside : x ∈ M.domain i) (there : y ∈ L.domain t) {δ : ℝ} (hd : 0 ≤ δ)
    (near : ∀ v j, |M.tangent i x v (R.ambientSlot j) -
      L.tangent t y (R.promotionInput ξ v) j| ≤ δ * ‖v‖) (v : Space (X.n + e)) :
    let b := fderiv ℝ (L.square t) y (R.promotionInput ξ v)
    ‖b - b (Fin.natAdd Y.n ξ) • (Pi.single (Fin.natAdd Y.n ξ) 1 : Space (Y.n + (e + 1)))‖ ≤
      ‖fderiv ℝ (M.square i) x v‖ + δ * ‖v‖ := by
  dsimp only
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  by_cases hj : j = Fin.natAdd Y.n ξ
  · rw [hj, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self, norm_zero]
    positivity
  rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, sub_zero]
  have h := norm_le_pi_norm (fderiv ℝ (M.square i) x v) (R.promotionPosition ξ j)
  rw [M.square_tangent inside, promotion_square_position retain extra j hj, Real.norm_eq_abs] at h
  rw [L.square_tangent there, Real.norm_eq_abs]
  have step := near v (L.squarePosition j)
  rw [abs_sub_comm] at step
  linarith [abs_sub_abs_le_abs_sub (L.tangent t y (R.promotionInput ξ v) (L.squarePosition j))
    (M.tangent i x v (R.ambientSlot (L.squarePosition j)))]

#print axioms compared.promotion_tangent
#print axioms promotion_square_position
#print axioms promotion_lower_tangent

end Hilbert16.CleanRoom.LiftRequest
