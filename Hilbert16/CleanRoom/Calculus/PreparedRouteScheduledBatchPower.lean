import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchAccuracy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPowerLower
/-! # The solved Taylor comparison on sliced power balls -/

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

def widthExponent := extendScaleCoefficient (S.composite G).oldNode (exponentCoordinates D.m ν)

theorem width_pos (strict : 0 < ν) : 0 < exponentOfCoordinates G.result.m (S.widthExponent G) :=
  scheduled_extended_strict _ (by rwa [exponentOfCoordinates_coordinates])

theorem width_read (x : Space (G.result.n + G.result.k)) (hx : x ∈ G.result.field.core.realDomain) :
    monomialValue G.result.field (S.widthExponent G) x =
      D.field.monomial ν ((S.composite G).map x) :=
  scheduled_monomial_map (D := D) (E := G.result) (S.composite G).toRealPacketMap _ _ hx

/-- At every selected sequence of reference inputs, including
the images of a subsequent suffix, all independent derivatives
are controlled on power balls cut only to the original free positions.
Source: `05-elimination.tex:264–281,307–332,383–400`. -/
theorem nearIn (uncut : D.NoCut) (form : ScheduledRatio r) (strict : 0 < ν)
    (axis : Fin D.n) (center : D.b axis = 0)
    (coordinate : ∀ x ∈ D.field.core.realDomain, (D.slots w).value x = x (Fin.castAdd D.k axis))
    (i : Fin t) {f : Space (D.n + D.k) → ℝ} (read : ScheduledPreparedState.Reading D.slots D.anchors f)
    (positive : (read.next.fields read.slot).Positive) (order target : ℕ)
    (operand : v i = reverseTaylor (Fin.castAdd D.k axis) (target + order + 1) f)
    {s : ℕ → ℕ} {z : ℕ → Space (G.result.n + G.result.k)} {p : ℕ}
    (near : G.result.NearSamples s z) (hs : StrictMono s) (power : 1 ≤ p) :
    NearIn z (monomialValue G.result.field (S.widthExponent G) ∘ z) p (frozenSlice G.result.oldFree z)
      order target (fun _ => (G.result.slots (G.slot (S.output i))).value)
        (fun _ => f ∘ transverseCenter (Fin.castAdd D.k axis) ∘ (S.composite G).map) := by
  obtain ⟨C, hC, bound⟩ := S.accuracy G uncut form strict axis center coordinate i read positive order target operand
  have good := G.uncut (S.uncut uncut)
  apply near.nearIn hs good (S.width_pos G strict) power hC
  · obtain ⟨_, _, an⟩ := uncut.operand_jets read positive 0
    have old := (ScheduledPreparedEndpoint.center_inputs (D := D) axis center).comp (S.inputs G uncut)
    filter_upwards [good.source_inside, old.eventually an] with x hx centerAn
    let j := G.slot (S.output i)
    have inside := (G.result.chain.rawReady.2.2.2 j).symm.subset hx
    refine ⟨((G.result.slots j).analytic x inside).contDiffAt, ?_⟩
    exact ((analyticAt_transverseCenter (Fin.castAdd D.k axis) centerAn.1).comp
      ((S.composite G).analytic x hx)).contDiffAt
  · filter_upwards [good.source_inside, bound] with x hx h j hj
    rw [S.width_read G _ hx]
    exact h j hj

end Hilbert16.CleanRoom.Route.ScheduledBatch
