import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Items
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePreplanKeepsRooms
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.PlanMonotone
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.Retest.FormalArray
/-! # Fitted rooms retained by the ordinary function source radius -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem coordinateRadius_dist_lt
    (P : RealPacketField Tag F n b) (I : Input n b) (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (I.core P) (K.overlay O) L)
    {z : ComplexSpace n} (hz_room : z ∈ closure O.ordinary.larger)
    {c : ℝ} (hc : 0 < c) (h1c : 1 ≤ c)
    (hz_dist : dist z (fun j => (b j : ℂ)) < c * coordinateSourceRadius P.core K) :
    dist z (fun j => (b j : ℂ)) < c * coordinateSourceRadius P.core L := by
  exact coordinateSourceRadius_dist_lt_of_items P.core K L
    (fun t ht hn U mem => hfit.2.2 U (Or.inl ⟨t, ht, hn, List.mem_cons_of_mem _ mem⟩) hz_room)
    (fun x hx hn U mem => hfit.2.2 U (Or.inr (Or.inl ⟨x, hx, hn, List.mem_cons_of_mem _ mem⟩)) hz_room)
    (fun u hu hn U mem => hfit.2.2 U (Or.inr (Or.inr ⟨u, hu, hn, List.mem_cons_of_mem _ mem⟩)) hz_room)
    hc h1c hz_dist

/-- The fixed argument cap and the retained item keys preserve a fitted
comparison room at an unchanged ordinary input room. -/
theorem Input.preplan_keepsFittedRooms (I : Input n b) (P : RealPacketField Tag F n b) :
    PreparationKeepsFittedRooms (I.core P) (fun R => (I.preplan P R).working) := by
  intro K L O _hKL hord hfit hO
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsmall, hlarge, -⟩ := hO
  have radius_lt {z : ComplexSpace n} (hz : z ∈ closure O.ordinary.larger)
      {c : ℝ} (hc : 0 < c) (h1c : 1 ≤ c)
      (hd : dist z (fun j => (b j : ℂ)) < c * I.sourceRadius P K) :
      dist z (fun j => (b j : ℂ)) < c * I.sourceRadius P L := by
    have hcoord : dist z (fun j => (b j : ℂ)) < c * coordinateSourceRadius P.core K :=
      hd.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le)
    have hnew := coordinateRadius_dist_lt P I K L O hfit hz hc h1c hcoord
    have hcap : dist z (fun j => (b j : ℂ)) < c * I.radius :=
      hd.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le)
    rw [Input.sourceRadius, mul_min_of_nonneg _ _ hc.le]
    exact lt_min hnew hcap
  constructor
  · intro z hz
    have hzK := hsmall hz
    change z ∈ (sourceFloor (I.core P) L.ordinary).smaller ∩
      Metric.ball (fun j => (b j : ℂ)) (I.sourceRadius P L)
    refine ⟨by simpa only [← hord] using hzK.1, ?_⟩
    simpa only [one_mul, Metric.mem_ball] using
      radius_lt (subset_closure (O.ordinary.closure_inside (subset_closure hz)))
      zero_lt_one le_rfl (by simpa only [one_mul] using Metric.mem_ball.mp hzK.2)
  · intro z hz
    have hzK := hlarge hz
    change z ∈ (sourceFloor (I.core P) L.ordinary).larger ∩
      Metric.ball (fun j => (b j : ℂ)) (2 * I.sourceRadius P L)
    refine ⟨by simpa only [← hord] using hzK.1, ?_⟩
    exact radius_lt (subset_closure hz) (by norm_num) (by norm_num)
      (Metric.mem_ball.mp hzK.2)

end Hilbert16.OrdinaryPacketPackages.FunctionSource
