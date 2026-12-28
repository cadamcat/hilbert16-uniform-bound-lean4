import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorTests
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
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.TangentAtAnchor
import Hilbert16.CleanRoom.TangentBound
import Hilbert16.CleanRoom.TangentProjection
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessEstimate
import Hilbert16.CleanRoom.ThicknessLinear
import Hilbert16.CleanRoom.ThicknessPermutation
import Hilbert16.CleanRoom.ThicknessResponseAtAnchor
/-! # The inverse Jacobian loss of the lifted thickness layout

Apply the lower inverse of the actual center layout before controlling
the fresh variable. The estimates compare every nontransverse reading,
including all records. Thus the derivative of the strict width can be
applied directly to the full input tangent. The resulting inverse loss
is the sum of the center loss and the thickness exponent.
Source: `05-elimination.tex:319–352,378–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy budget pw cnt exponent : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e r} {p : CommonInputs D E R.mode.fresh}
  {time : ℕ → ℕ} {u : ℝ} {fresh : Fin E.n} {ρ : ℕ → ℝ}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space D.m} {powers : Powers}

set_option maxHeartbeats 1500000 in
theorem compared.thickness_jacobian (calculus : Packages.FormulaPacketClosure source)
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time ρ pw budget γ)
    (thick : R.mode.fresh = 1) (perm : M.perm = thicknessOrder thick p)
    (extra : ∀ j, M.exogenous j = R.ambientSlot (L.exogenous j))
    (eq : R.ThicknessEquation V.earlier u time fresh)
    (hits : C.Hits) (bounds : L.Bounds (ρ ∘ R.referenceIndex) order powers none)
    (unit : ∀ᶠ i in atTop, 0 < ρ (R.referenceIndex i) ∧ ρ (R.referenceIndex i) ≤ 1)
    (scale : ∀ i, R.referenceTransverse i = ρ (R.referenceIndex i) ^ exponent)
    (depth : powers.inverseJacobian + exponent < accuracy) (le : 1 + accuracy ≤ budget) :
    M.JacobianBound id M.anchor (V.hitScale ρ) (powers.inverseJacobian + exponent) := by
  obtain ⟨K, hK, near⟩ := row.tangent_at_anchor thick perm hits le
  have aligned := row.final_anchor
  have estimate := row.inputs le
  obtain ⟨retain, clock, strict, index, keep, _, _, lim, units, _⟩ := row
  have ht := strict.tendsto_atTop
  have onClock (i : ℕ) : V.hitScale ρ i = ρ (R.referenceIndex (time i)) := congrArg ρ (index i)
  have center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i := by
    filter_upwards [aligned] with i hi
    exact M.assemble_anchor_of_free i (R.start_free_of_tracking V retain clock hits p i (time i) (index i) hi)
  have response := eq.response_at_anchor calculus thick perm retain keep ht index aligned center
    estimate lim (units.mono fun _ h => h.1)
    (fun i => (scale (time i)).trans (congrArg (· ^ exponent) (onClock i).symm)) (by omega)
  obtain ⟨B, hB, input⟩ := bounds.tangent_bound hits unit
  obtain ⟨_, _, _, A₀, _, _, _, hA, old⟩ := bounds
  let loss := thicknessLossConstant A₀ B 2
  have positive : 0 < loss := hA.trans_le (le_max_left _ _)
  have small := thickness_error_small depth lim (units.mono fun _ h => h.1) loss K
  refine ⟨2 * loss, by positivity, ?_⟩
  filter_upwards [center, ht.eventually old, ht.eventually input, near, response, small, units]
    with i hi h₀ h₁ h₂ h₃ h₄ hu
  have here : M.anchor i ∈ M.domain i := by
    change M.assemble i (M.anchor i) ∈ E.field.core.realDomain
    rw [hi]
    exact E.anchors.admissible _
  have there : L.anchor (time i) ∈ L.domain (time i) := by
    change L.assemble (time i) (L.anchor (time i)) ∈ D.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact D.anchors.admissible _
  have delta := mul_nonneg hK.le (pow_nonneg hu.1.le accuracy)
  have inv := h₀.2.2.2.1
  have norm := h₀.2.2.2.2.1
  rw [id_eq, pow_add]
  refine thickness_linear_bound _ (fderiv ℝ (L.square (time i)) (L.anchor (time i)))
    (M.tangent i (M.anchor i)) R.dropParameter R.parameter
    (pow_pos hu.1 _) (pow_le_one₀ hu.1.le hu.2) (pow_pos hu.1 _) (pow_le_one₀ hu.1.le hu.2)
    hA hB.le (by norm_num : (0 : ℝ) ≤ 2) delta inv ?_ R.norm_split
    (lower_tangent retain extra here there delta h₂)
    (ambient_tangent retain here delta hB.le h₁ h₂) h₃ h₄
  rw [onClock]
  exact norm

#print axioms compared.thickness_jacobian

end Hilbert16.CleanRoom.LiftRequest
