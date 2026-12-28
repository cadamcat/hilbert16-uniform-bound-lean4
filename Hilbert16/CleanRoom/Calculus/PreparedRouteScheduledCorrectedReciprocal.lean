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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchReciprocal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDivisorLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLogarithmicJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The literal formula for a corrected reciprocal -/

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

def correctedReciprocal : PacketFormula (G.result.d + 1) G.result.n G.result.m G.result.k :=
  let δ := -(extendScaleCoefficient (S.composite G).oldNode γ)
  let f : PacketFormula (G.result.d + 1) G.result.n G.result.m G.result.k :=
    .mul (.base (G.slot (S.output i))) (.monomial δ)
  .mul f.unitInverse (.monomial δ)

include uncut form strict coordinate moderate in
theorem corrected_formula (formation : ScheduledPreparedFormationOn source) {depth : ℕ} (nonempty : 0 < depth)
    (operand : v i = reverseTaylor (Fin.castAdd D.k axis) depth (monomialValue D.field γ)) :
    Stage.wellFormed G.result.slots G.result.anchors (S.correctedReciprocal G i γ) ∧
    ∀ x ∈ G.result.field.core.realDomain,
      value G.result.slots (S.correctedReciprocal G i γ) x =
        ((G.result.slots (G.slot (S.output i))).value x)⁻¹ := by
  obtain ⟨valid, _, eq⟩ := S.inverse G formation uncut form strict axis coordinate i γ moderate depth nonempty operand
  refine ⟨⟨valid, trivial⟩, fun x hx => ?_⟩
  rw [S.outputs G i x hx]
  exact eq x hx

include uncut form strict coordinate near hs power in
/-- The receiving formula contains only the original monomial
division and the inverse of an ordinary unit. It approximates the
centered reciprocal in every independent direction and has at most
the specified forward loss.
Source: `05-elimination.tex:264–281,283–317,383–400`. -/
theorem corrected_estimates (formation : ScheduledPreparedFormationOn source)
    (center : D.b axis = 0) (nonnegative : 0 ≤ exponentOfCoordinates D.m γ)
    (order target : ℕ)
    (operand : v i = reverseTaylor (Fin.castAdd D.k axis)
      (target + ((moderate.lowerPower + 1) * (order + 1) + (moderate.lowerPower + 1) * (order + 1)) + order + 1)
      (monomialValue D.field γ)) :
    let M := (S.composite G).map
    let field := value G.result.slots (S.correctedReciprocal G i γ)
    let centered := monomialValue D.field γ ∘ transverseCenter (Fin.castAdd D.k axis) ∘ M
    let W := monomialValue G.result.field (S.widthExponent G) ∘ z
    let cut := frozenSlice G.result.oldFree z
    let loss := (moderate.lowerPower + 1) * (order + 1)
    GrowIn z W p cut order loss (fun _ => field) ∧
    NearIn z W p cut order target (fun _ => field) (fun _ x => (centered x)⁻¹) := by
  intro M field centered W cut loss
  have good := G.uncut (S.uncut uncut)
  have small : Tendsto W atTop (𝓝 0) :=
    (good.monomial_zero (S.width_pos G strict)).comp (near.tendsto_source hs)
  have nonneg : ∀ᶠ a in atTop, 0 ≤ W a := Eventually.of_forall fun _ => (Real.exp_pos _).le
  obtain ⟨_, eq⟩ := S.corrected_formula G uncut form strict axis coordinate i γ moderate formation
    (Nat.succ_pos _) operand
  obtain ⟨growth, _, close⟩ := S.reciprocal G uncut form strict axis coordinate i γ moderate near hs power
    formation center nonnegative order target operand
  have germs : ∀ᶠ a in atTop, ∀ x ∈ region z W p cut 1 a,
      (fun y => ((G.result.slots (G.slot (S.output i))).value y)⁻¹) =ᶠ[𝓝 x] field := by
    filter_upwards [near.powerBall_inside hs good small power 1] with a on x hx
    filter_upwards [G.result.field.core.realDomain_open.mem_nhds (on hx)] with y hy
    exact (eq y hy).symm
  exact ⟨growth.congr ⟨1, one_pos, germs⟩ nonneg,
    close.congr ⟨1, one_pos, germs.mono fun a h x hx => ⟨h x hx, .rfl⟩⟩ nonneg⟩

#print axioms corrected_formula
#print axioms corrected_estimates

end Hilbert16.CleanRoom.Route.ScheduledBatch
