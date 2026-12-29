import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleValues
/-! # The two numerical exits at a regular derivative coordinate -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest Hilbert16.OneRateLayers

variable {i : Fin (D.d+1)} {δ : NumericalWidth}

theorem ScheduledTransverse.small (transverse : ScheduledTransverse D i) :
    Tendsto (scheduledSamples D i) atTop (𝓝 0) := by
  obtain ⟨g, an, z, last, coeff, zero, slope⟩ := transverse
  have limit := selected_directional_jet_tendsto_frozen (B := D.anchors) (D.chain.rawReady.1.complex i)
    (D.chain.rawReady.2.2.1 i) (fun _ _ => rfl) (D.chain.solverReady.2.1 i) an coeff z 0
    D.anchors.point id strictMono_id D.anchors.ordinary_converges (fun _ => rfl)
  rw [iteratedFDeriv_zero_apply, zero] at limit
  exact limit

set_option maxHeartbeats 600000 in
/-- The nonzero first-order samples are attained on one actual
promotion graph. The selected monomial gives a unit and a uniform
inverse power for every requested physical slice.
Source: `05-elimination.tex:103–135,627–635,710–729`. -/
theorem ScheduledCurrentRetest.first_visible (current : ScheduledCurrentRetest D)
    (laws : ScheduledPreparedRouteLaws source) (graph : D.GraphRecipe) (uncut : D.NoCut)
    (transverse : ScheduledTransverse D i) (visible : Visible δ (scheduledSamples D i)) :
    ∃ (R : ScheduledPromotionReplay D (packetOrdinaryFlag D.field.core D.anchors) (scheduledSamples D i))
      (U : R.Calibrated) (G : U.Solution i),
      ScheduledRebasedStart R.extension G.result ∧ G.result.NoCut ∧ G.result.n ≤ D.n ∧
      (D.chain.Through → G.result.chain.Through) ∧
      (let j := G.slot (R.paired.slot i)
       FirstPairedExponent (G.result.slots j).core G.exponent ∧
       ∃ (f : Space G.result.n → ℝ) (an : AnalyticAt ℝ f G.result.b),
         (∀ side, ((G.result.slots j).core.tree.array side).coeff G.exponent = realCoefficientGerm f an) ∧
         f G.result.b ≠ 0) ∧
      ∀ (z : Fin D.n), z.val+1 = D.n → ∀ {q : ℕ} (B : ScheduledRatioGraph.Slice D z q),
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in atTop,
          let L := G.ratioGraph.jacobian R.paired z B (G.result.anchors.point a)
          let v := |scheduledSamples D i (G.selected a)|
          0 < v ∧ v ^ 2 ≤ G.result.field.monomial G.exponent (G.result.anchors.point a) ∧
          L.IsInvertible ∧ ‖L.inverse‖ ≤ C * (v ^ 2)⁻¹ := by
  obtain ⟨R, _, prior, _, ⟨U⟩⟩ :=
    current.calibrate graph uncut _ transverse.small visible.nonzero
  obtain ⟨G⟩ := U.solve laws transverse (fun _ => rfl)
  refine ⟨R, U, G, prior.of_initial G.initial, G.uncut (R.history.noCut uncut), ?_,
    fun h => G.hit (R.through h), G.leading_unit laws.formation transverse,
    fun z last _ B => G.sample_inverse laws.formation uncut prior transverse transverse.small
      visible.nonzero z last B⟩
  rcases G.degree with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

end Hilbert16.CleanRoom.Route
