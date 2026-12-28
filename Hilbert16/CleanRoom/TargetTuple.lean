import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticZeroCoefficient
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.TargetApproximation
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # A genuine ordinary radius for the simultaneous analytic tuple -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Target

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (Y : Fin s → RealPacketField T F n b)
  (U : Set (ComplexSpace s))

/-- The actual evaluation domain includes the input constraints
of every operand. -/
def region : Set (Space (n+k)) :=
  {x | x ∈ C.realDomain ∧ (∀ i, x ∈ (Y i).core.realDomain) ∧
       (fun i => (Y i).core.realFunction x) ∈ U}

theorem region_open (op : IsOpen U) : IsOpen (region C Y U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨central,inside,value⟩
  have continuous : ContinuousAt (fun y i => (Y i).core.realFunction y) x :=
    continuousAt_pi.mpr fun i => ((Y i).core.realFunction_analytic x (inside i)).continuousAt
  have all (i) : ∀ᶠ y in 𝓝 x, y ∈ (Y i).core.realDomain :=
    (Y i).core.realDomain_open.mem_nhds (inside i)
  exact inter_mem (C.realDomain_open.mem_nhds central)
    (inter_mem (eventually_all.mpr all) (continuous.eventually (op.mem_nhds value)))

/-- The same ordinary ball works simultaneously for the initial
context and all calculated arguments. Its radius is fixed before
the choice of the free target sequence.
Source: `04-calculus.tex:197–209,223–241,561–586,623–652`. -/
theorem analytic_box (op : IsOpen U)
    (agree : Compatible C (fun i => (Y i).core))
    (laws : ∀ i, ComplexDatumLaw (Y i).core) (pos : ∀ i, (Y i).Positive)
    (admitTuple : Calculation.ordinaryTuple (fun i => (Y i).core) b ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ {S : PacketRequest m n k b} (A : PacketTargets C S),
      ∀ᶠ j in atTop, ∀ t ∈ ball b r, Fin.append t (packetFreeInput (A.point j)) ∈
        region C Y U := by
  classical
  obtain ⟨ε,positive,inside⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds admitTuple)
  choose r hr pay using fun i => close_to_constant (Q := Y i) (agree i) (laws i) (pos i)
    true positive
  have balls : ∀ᶠ t in 𝓝 b, ∀ i, t ∈ ball b (r i) :=
    eventually_all.mpr fun i => ball_mem_nhds b (hr i)
  obtain ⟨δ,good,whole⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (C.ordinaryDomain_open.mem_nhds C.ordinary_contains) balls)
  refine ⟨δ,good,?_⟩
  intro S A
  filter_upwards [eventually_all.mpr fun i => pay i A] with j hj t ht
  let x := Fin.append t (packetFreeInput (A.point j))
  have each (i) := hj i t ((whole ht).2 i)
  refine ⟨(C.real_domain_product _).mpr ?_,fun i => (each i).1,inside ?_⟩
  · simp only [Fin.append_left,Fin.append_right]
    exact ⟨(whole ht).1,((C.real_domain_product _).mp (A.point_admissible j)).2⟩
  · apply mem_ball.mpr
    refine (dist_pi_lt_iff positive).mpr fun i => ?_
    change dist ((Y i).core.realFunction x) _ < ε
    have mem : x ∈ (Y i).core.realDomain := (each i).1
    rw [← (Y i).core.realFunction_identity x mem,(Y i).actual x mem]
    exact (each i).2

#print axioms region_open
#print axioms analytic_box

end Hilbert16.CleanRoom.Target
