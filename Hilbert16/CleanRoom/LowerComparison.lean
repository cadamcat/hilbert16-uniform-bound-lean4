import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerCoercive
import Hilbert16.CleanRoom.LowerColumns
import Hilbert16.CleanRoom.LowerDirections
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.LowerResponse
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TangentAtAnchor
import Hilbert16.CleanRoom.TangentOnBall
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.ThicknessLinear
import Hilbert16.CleanRoom.ThicknessPermutation
/-! # Lower inverse records of a thickness lift

The radius exponent exceeds the lower inverse loss. On this ball
the variation of the square derivative and the Taylor error can
both be absorbed. In the fresh column only the Taylor error survives
and the depth pays for the application of the lower inverse.
Source: `05-elimination.tex:319–352,383–400,425–435,912–929`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order pw accuracy budget cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e r}
  {proj : CommonInputs J I 1} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ}
  {ρ : ℕ → ℝ} {γ : Fin cnt → Space D.m} {old : Powers}

theorem lower_errors_small {b s : ℕ} (depth : b < s) (room : b < pw)
    (lim : Tendsto ρ atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < ρ i)
    (A B K : ℝ) :
    ∀ᶠ i in atTop, A * (K * ρ i ^ s + B * ρ i ^ pw) ≤ ρ i ^ b / 2 := by
  have first := thickness_error_small (a := b) (p := 0) (t := s) depth lim pos (2 * A) K
  have second := thickness_error_small (a := b) (p := 0) (t := pw) room lim pos (2 * A) B
  filter_upwards [first, second] with i h₁ h₂
  rw [pow_zero, mul_one] at h₁ h₂
  linarith

set_option maxHeartbeats 1500000 in
theorem compared.lower_records
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time ρ pw budget γ)
    (thick : R.mode.fresh = 1) (perm : M.perm = thicknessOrder thick p)
    (records : ∀ j, M.records j = R.ambientSlot (L.records j))
    (hits : C.Hits) (bounds : L.Bounds (ρ ∘ R.referenceIndex) order old none)
    (room : old.inverseJacobian < pw)
    (depth : old.inverseJacobian + accuracy + 2 ≤ budget) :
    R.lowerRecords M ρ pw pw accuracy := by
  let s := old.inverseJacobian + accuracy + 1
  obtain ⟨c, B, K, hc, hB, hK, all⟩ :=
    row.tangent_on_ball (accuracy := s) thick perm hits (by unfold s; omega)
  obtain ⟨_, _, _, A₀, _, _, _, hA, base⟩ := bounds
  have aligned := row.final_anchor
  obtain ⟨retain, _, strict, index, keep, _, _, lim, units, _⟩ := row
  have small := lower_errors_small (s := s) (by unfold s; omega) room lim
    (units.mono fun _ h => h.1) A₀ B K
  let H := feedbackConstant A₀ B K
  have hH : 0 < H := (by positivity : 0 < 2 * A₀).trans_le (le_max_left _ _)
  apply R.lowerRecords_of_response hc hH
  filter_upwards [all, aligned, strict.tendsto_atTop.eventually base, units, small]
    with i hi ha ho hu hs x hx
  let w := V.hitScale ρ i
  have hw : 0 < w := hu.1
  have here := hi (M.anchor i) (mem_ball_self (mul_pos hc (pow_pos hu.1 _)))
  have there : L.anchor (time i) ∈ L.domain (time i) := by
    change L.assemble (time i) (L.anchor (time i)) ∈ D.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact D.anchors.admissible _
  have near := here.2.2.2
  rw [dropParameter_anchor thick keep perm ha] at near
  obtain ⟨inside, recs, variation, close⟩ := hi x hx
  have delta : 0 ≤ K * w ^ s := by positivity
  have epsilon : 0 ≤ B * w ^ pw := by positivity
  have bound : ‖(fderiv ℝ (L.square (time i)) (L.anchor (time i))).inverse‖ ≤
      A₀ * (w ^ old.inverseJacobian)⁻¹ := by
    rw [show w = ρ (R.referenceIndex (time i)) from congrArg ρ (index i)]
    exact ho.2.2.2.2.1
  have inverse := lower_inverse (R := R) hA (pow_pos hw old.inverseJacobian)
    ho.2.2.2.1 bound hs ((R.lowerOut ∘L fderiv ℝ (M.square i) x) ∘L R.lowerIn)
    (lower_projection retain here.1 there delta epsilon near variation)
  have both := lowerResponse_of_columns (R := R) (a := accuracy) hB hK hw hu.2
    (show old.inverseJacobian + accuracy ≤ s by unfold s; omega)
    _ _ inverse recs (fresh_columns retain records inside delta close)
  have inv_le : (w ^ old.inverseJacobian)⁻¹ ≤ (w ^ pw)⁻¹ :=
    inv_anti₀ (pow_pos hw _) (pow_le_pow_of_le_one hw.le hu.2 room.le)
  exact ⟨inside, both.1, both.2.1.trans (mul_le_mul_of_nonneg_left inv_le hH.le), both.2.2⟩

#print axioms lower_errors_small
#print axioms compared.lower_records

end Hilbert16.CleanRoom.LiftRequest
