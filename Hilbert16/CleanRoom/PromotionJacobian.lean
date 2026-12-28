import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionAssembly
import Hilbert16.CleanRoom.PromotionEstimate
import Hilbert16.CleanRoom.PromotionLayout
import Hilbert16.CleanRoom.PromotionLinear
import Hilbert16.CleanRoom.PromotionPermutation
import Hilbert16.CleanRoom.PromotionRecords
import Hilbert16.CleanRoom.PromotionSlots
import Hilbert16.CleanRoom.PromotionTangent
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SchurColumn
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.TangentBound
/-! # The whole inverse estimate after elimination of the lower outputs

Use the center inverse at the selected center anchors. Its response
to the distinguished residual and the differentiated comparison
are both taken beyond the fixed inverse loss. The transverse
estimate then controls the only remaining direction. All coordinates
of the completed input map enter this calculation.
Source: `05-elimination.tex:233–252,319–381,847–864`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order member pw cnt budget : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C (e + 1) r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e (r + 1)}
  {proj : CommonInputs J I 1} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ}
  {γ : Fin cnt → Space D.m} {ξ : Fin (e + 1)} {old : Powers}
  {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k}

set_option maxHeartbeats 3000000 in
theorem compared.promotion_jacobian_of_response (calculus : Packages.FormulaPacketClosure source)
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time
      R.ambientReferenceTransverse pw budget γ)
    (mode : R.mode = .promotion d a q ξ)
    (perm : M.perm = promotionOrder (promotion_no_fresh mode) p ξ)
    (extra : M.exogenous = R.promotionExtras ξ)
    (hits : C.Hits) (bounds : L.Bounds R.referenceTransverse (max order 2 + 1) old none)
    (schur : R.SchurAt old (max order 2 + 1) member)
    (depth : promotionLoss old < member) (le : promotionLoss old + 2 ≤ budget)
    {H : ℝ} (hH : 0 ≤ H)
    (response : ∀ᶠ i in atTop, ∀ v (u : ℝ),
      V.hitScale R.ambientReferenceTransverse i * |u| ≤ H *
        (‖fderiv ℝ (M.square i) (M.anchor i) v‖ +
        ‖M.tangent i (M.anchor i) v -
          u • (Pi.single (R.ambientSlot (L.exogenous ξ)) 1 : Space (I.n + I.k))‖)) :
    M.JacobianBound id M.anchor (V.hitScale R.ambientReferenceTransverse) (promotionLoss old) := by
  let s := promotionLoss old + 1
  obtain ⟨K, hK, near⟩ := row.promotion_tangent (accuracy := s) (promotion_no_fresh mode)
    perm hits (by unfold s; omega)
  have aligned := row.final_anchor
  obtain ⟨retain, clock, strict, index, keep, _, _, lim, units, _⟩ := row
  have ht := strict.tendsto_atTop
  have onClock : V.hitScale R.ambientReferenceTransverse = R.referenceTransverse ∘ time :=
    R.selected_scale V.earlier index
  have unit := (R.reference_scale calculus).1
  obtain ⟨K', hK', column⟩ := schur.column mode (by omega) hits (unit.mono fun _ h => h.1)
  obtain ⟨B, hB, input⟩ := bounds.tangent_bound hits unit
  obtain ⟨_, _, _, A₀, _, _, _, hA, base⟩ := bounds
  let loss := promotionLossConstant A₀ B H
  have positive : 0 < loss := by unfold loss promotionLossConstant; positivity
  have small := promotion_error_small (a := old.inverseJacobian) (t := s) (Nat.lt_succ_self _)
    lim (units.mono fun _ h => h.1) loss (K + K')
  refine ⟨2 * loss, by positivity, ?_⟩
  filter_upwards [aligned, ht.eventually base, ht.eventually input, near, ht.eventually column,
    response, small, units] with i ha ho hb hn hc hr hs hu
  let w := V.hitScale R.ambientReferenceTransverse i
  have hw : 0 < w := hu.1
  have eq : w = R.referenceTransverse (time i) := congrFun onClock i
  have here : M.anchor i ∈ M.domain i := by
    change M.assemble i (M.anchor i) ∈ E.field.core.realDomain
    rw [M.assemble_anchor_of_free i
      (R.start_free_of_tracking V retain clock hits p i (time i) (index i) ha)]
    exact E.anchors.admissible _
  have there : L.anchor (time i) ∈ L.domain (time i) := by
    change L.assemble (time i) (L.anchor (time i)) ∈ D.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact D.anchors.admissible _
  have inv := ho.2.2.2.1
  have norm := ho.2.2.2.2.1
  rw [← eq] at norm hc
  have col := hc.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hw.le hu.2 (show s ≤ member from depth)) hK'.le)
  have hd : 0 ≤ K * w ^ s := by positivity
  have he : 0 ≤ K' * w ^ s := by positivity
  have close := promotion_lower_tangent retain extra here there hd hn
  have error := promotion_record_tangent retain here there hd he hB.le inv hb col hn
  rw [id_eq, promotionLoss, pow_add, Nat.mul_comm 2 old.inverseJacobian, pow_mul, pow_one]
  rw [add_mul K K'] at hs
  refine promotion_linear_bound _ (fderiv ℝ (L.square (time i)) (L.anchor (time i)))
    (M.tangent i (M.anchor i)) (R.promotionInput ξ) (Fin.natAdd Y.n ξ)
    (R.ambientSlot (L.exogenous ξ)) (pow_pos hw old.inverseJacobian)
    (pow_le_one₀ hw.le hu.2) hw hu.2 hA hB.le hH (add_nonneg hd he)
    inv norm (R.promotionInput_norm ξ) ?_ error (fun v => hr v _) hs
  exact fun v => (close v).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he) (norm_nonneg _)))

#print axioms compared.promotion_jacobian_of_response

end Hilbert16.CleanRoom.LiftRequest
