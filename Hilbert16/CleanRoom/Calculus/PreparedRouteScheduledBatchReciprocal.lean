import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDivisorLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPowerLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Differentiated cost of the two reciprocal factors -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledBatch

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}
  (S : ScheduledBatch D.chain v)
  (G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r)

variable (uncut : D.NoCut) (form : ScheduledRatio r) (strict : 0 < ν)
  (axis : Fin D.n)
  (coordinate : ∀ x ∈ D.field.core.realDomain, (D.slots w).value x = x (Fin.castAdd D.k axis))
  (i : Fin t) (γ : Space D.m) (moderate : D.SourceModerate γ (exponentCoordinates D.m ν))
  {s : ℕ → ℕ} {z : ℕ → Space (G.result.n + G.result.k)} {p : ℕ}
  (near : G.result.NearSamples s z) (hs : StrictMono s) (power : 1 ≤ p)

include uncut form strict coordinate near hs power

theorem divisor_bounds {depth : ℕ} (nonempty : 0 < depth)
    (operand : v i = reverseTaylor (Fin.castAdd D.k axis) depth (monomialValue D.field γ)) :
    let M := (S.composite G).map
    let field := (G.result.slots (G.slot (S.output i))).value
    let centered := monomialValue D.field γ ∘ transverseCenter (Fin.castAdd D.k axis) ∘ M
    let W := monomialValue G.result.field (S.widthExponent G) ∘ z
    let cut := frozenSlice G.result.oldFree z
    LowerIn z W p cut (moderate.lowerPower + 1) (fun _ => field) ∧
    LowerIn z W p cut (moderate.lowerPower + 1) (fun _ => centered) := by
  intro M field centered W cut
  have good := G.uncut (S.uncut uncut)
  have order : 0 < exponentOfCoordinates D.m (exponentCoordinates D.m ν) := by
    rwa [exponentOfCoordinates_coordinates]
  have bounds := moderate.divisor_lower uncut order (S.inputs G uncut) axis
    (show 0 < |r D.b| + 1 by positivity) (S.width_bound G uncut form axis coordinate) nonempty
  constructor
  · apply near.lowerIn hs good (S.width_pos G strict) power (C := 2)
    filter_upwards [good.source_inside, bounds] with x hx h
    change monomialValue G.result.field (S.widthExponent G) x ^ moderate.lowerPower ≤
      2 * |(G.result.slots (G.slot (S.output i))).value x|
    rw [S.width_read G _ hx, S.outputs G _ _ hx, operand]
    exact h.1
  · apply near.lowerIn hs good (S.width_pos G strict) power (C := 2)
    filter_upwards [good.source_inside, bounds] with x hx h
    rw [S.width_read G _ hx]
    exact h.2

/-- The moderation power belongs to the original divisor. The
derivative order fixes the loss before the requested accuracy and
the Taylor depth. Each reciprocal pays one such loss.
Source: `05-elimination.tex:283–317,383–386`. -/
theorem reciprocal (formation : ScheduledPreparedFormationOn source)
    (center : D.b axis = 0) (nonnegative : 0 ≤ exponentOfCoordinates D.m γ)
    (order target : ℕ)
    (operand : v i = reverseTaylor (Fin.castAdd D.k axis)
      (target + ((moderate.lowerPower + 1) * (order + 1) + (moderate.lowerPower + 1) * (order + 1)) + order + 1)
      (monomialValue D.field γ)) :
    let M := (S.composite G).map
    let field := (G.result.slots (G.slot (S.output i))).value
    let centered := monomialValue D.field γ ∘ transverseCenter (Fin.castAdd D.k axis) ∘ M
    let W := monomialValue G.result.field (S.widthExponent G) ∘ z
    let cut := frozenSlice G.result.oldFree z
    let loss := (moderate.lowerPower + 1) * (order + 1)
    GrowIn z W p cut order loss (fun _ x => (field x)⁻¹) ∧
    GrowIn z W p cut order loss (fun _ x => (centered x)⁻¹) ∧
    NearIn z W p cut order target (fun _ x => (field x)⁻¹) (fun _ x => (centered x)⁻¹) := by
  intro M field centered W cut loss
  have good := G.uncut (S.uncut uncut)
  have small : Tendsto W atTop (𝓝 0) :=
    (good.monomial_zero (S.width_pos G strict)).comp (near.tendsto_source hs)
  have units : ∀ᶠ a in atTop, 0 < W a ∧ W a ≤ 1 :=
    (small.eventually (ge_mem_nhds one_pos)).mono fun a h => ⟨Real.exp_pos _, h⟩
  have left := near.slot_growth hs good (S.width_pos G strict) power (G.slot (S.output i)) order
  obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start D.chain) (.monomial γ) trivial
  have pos := read.positive_of_bound (monomial_boundedNear D.field D.anchors γ nonnegative)
  have cmp := S.nearIn G uncut form strict axis center coordinate i read pos order
    (target + (loss + loss)) operand near hs power
  have right := cmp.symm.growIn left (units.mono fun _ h => ⟨h.1.le, h.2⟩)
  obtain ⟨lo, hi⟩ := S.divisor_bounds G uncut form strict axis coordinate i γ moderate near hs power
    (Nat.succ_pos _) operand
  refine ⟨left.reciprocal lo units, right.reciprocal hi units, ?_⟩
  have inv := cmp.reciprocal right lo hi (Nat.le_add_left _ _) units
  rw [Nat.add_sub_cancel] at inv
  exact inv

#print axioms divisor_bounds
#print axioms reciprocal

end Hilbert16.CleanRoom.Route.ScheduledBatch
