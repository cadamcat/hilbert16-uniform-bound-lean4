import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualBounds
/-! # The transverse derivative of the signed regular equation -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  {R : ScheduledPromotionReplay E O w}

/-- A regular last partial tends to its nonzero value uniformly on
shrinking ordinary neighborhoods. Source: `04-calculus.tex:561–605,675–687`. -/
theorem ScheduledTransverse.partial_limit {i : Fin (D.d + 1)}
    (regular : ScheduledTransverse D i) (uncut : D.NoCut) :
    ∃ (z : Fin D.n) (d : ℝ), z.val + 1 = D.n ∧ d ≠ 0 ∧
      Tendsto (fun x => fderiv ℝ (D.slots i).value x (Pi.single (Fin.castAdd D.k z) 1))
        D.sourceFilter (𝓝 d) := by
  obtain ⟨g, an, z, last, coeff, _, nonzero⟩ := regular
  refine ⟨z, _, last, nonzero, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  apply uncut.source_test
  intro B
  have limit := selected_directional_jet_tendsto_frozen (B := B) (D.chain.rawReady.1.complex i)
    (D.chain.rawReady.2.2.1 i) (fun _ _ => rfl) (D.chain.solverReady.2.1 i) an coeff z 1
    B.point id strictMono_id B.ordinary_converges (fun _ => rfl)
  rw [iteratedFDeriv_one_apply] at limit
  exact limit.eventually (ball_mem_nhds _ pos)

namespace ScheduledPromotionReplay.Calibrated

variable (U : R.Calibrated)

end ScheduledPromotionReplay.Calibrated

end Hilbert16.CleanRoom.Route
