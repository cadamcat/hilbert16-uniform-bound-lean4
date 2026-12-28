import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # Reading the ordinary germ on the corrected directional lines -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open PacketFormula Hilbert16.EliminationCharts

/-- The selected line limits determine the jets of the actual
ordinary limiting germ. The scalar identities are only required
as germs on the selected input neighborhoods.
Source: `04-calculus.tex:197–205,561–605`, `05-elimination.tex:777–802`. -/
theorem scheduled_line_limit {f g : Space (D.n+D.k) → ℝ}
    (uncut : D.NoCut) (read : ScheduledPreparedState.Reading D.slots D.anchors f)
    (pos : (read.next.fields read.slot).Positive) (L : OrdinaryPacketLimit (read.next.fields read.slot))
    (eq : ∀ᶠ x in D.sourceFilter, f =ᶠ[𝓝 x] g)
    (a : Fin D.n) {s : ℕ → ℕ} (hs : StrictMono s) (q : ℕ) {v : ℝ}
    (limit : Tendsto (fun b => iteratedDeriv q
      (fun t : ℝ => g (D.anchors.point (s b) + t • Pi.single (Fin.castAdd D.k a) 1)) 0)
        atTop (𝓝 v)) :
    iteratedFDeriv ℝ q L.value D.b (fun _ => Pi.single a 1) = v := by
  have original := selected_directional_jet_tendsto_frozen (B := D.anchors)
    (read.next.ready.1.complex read.slot) read.restriction read.value_on_result pos
    L.analytic_at L.zero_coefficient a q D.anchors.point id strictMono_id
    D.anchors.ordinary_converges (fun _ => rfl)
  obtain ⟨_, _, smooth⟩ := uncut.operand_jets read pos 0
  have on := (D.near_self.tendsto_source strictMono_id).eventually (eq.and smooth)
  apply tendsto_nhds_unique (original.comp hs.tendsto_atTop)
  refine limit.congr' ?_
  filter_upwards [hs.tendsto_atTop.eventually on] with b h
  let ξ := Fin.castAdd D.k a
  let dir : Space (D.n+D.k) := Pi.single ξ 1
  let x := D.anchors.point (s b)
  have an : AnalyticAt ℝ f x := h.2.1
  have along : Tendsto (fun t : ℝ => x + t • dir) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • dir) by fun_prop).tendsto 0
  have e : (fun t : ℝ => f (x+t • dir)) =ᶠ[𝓝 0] fun t => g (x+t • dir) := along.eventually h.1
  refine (e.iteratedDeriv_eq q).symm.trans ?_
  rw [iteratedDeriv_directional _ _ _ _ an.contDiffAt]
  exact (ambientJet_replicate an ξ q).symm

#print axioms scheduled_line_limit

end Hilbert16.CleanRoom.Route
