import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prepared ordinary limit at retained free inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryPacketLimit

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketRegimeWitness C}
  {Q : RealPacketField Tag F n b} {v : Space (n + k) → ℝ}

/-- The uniform estimates of a positive packet restriction give convergence
on the selected free clock, with the ordinary inputs tending to the base.
Source: `04-calculus.tex:197–205,561–586`; `05-elimination.tex:60–67,737–748`. -/
theorem tendsto_of_frozen (L : OrdinaryPacketLimit Q) (cut : PacketRestriction C Q.core)
    (value : EqOn Q.value v Q.core.realDomain)
    (x : ℕ → Space (n + k)) (clock : ℕ → ℕ) (grows : StrictMono clock)
    (ordinary : Tendsto (fun a => packetOrdinaryInput (x a)) atTop (𝓝 b))
    (free : ∀ a, packetFreeInput (x a) = packetFreeInput (A.point (clock a))) :
    Tendsto (fun a => v (x a)) atTop (𝓝 (L.value b)) := by
  obtain ⟨r, hr, estimates⟩ :=
    Hilbert16.CleanRoom.OrdinaryPacketLimit.uniform_of_restriction (A := A) L cut value
  have lim : Tendsto (fun a => L.value (packetOrdinaryInput (x a))) atTop (𝓝 (L.value b)) :=
    L.analytic_at.continuousAt.tendsto.comp ordinary
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [grows.tendsto_atTop.eventually (estimates (ε / 2) (half_pos hε)),
    ordinary.eventually (ball_mem_nhds b hr),
    lim.eventually (ball_mem_nhds _ (half_pos hε))] with a uniform near close
  have point : Fin.append (packetOrdinaryInput (x a)) (packetFreeInput (A.point (clock a))) = x a := by
    rw [← free a]
    exact Fin.append_castAdd_natAdd
  have delta := uniform _ near
  rw [point] at delta
  have first : dist (v (x a)) (L.value (packetOrdinaryInput (x a))) < ε / 2 := by
    rw [Real.dist_eq]
    exact delta
  exact (dist_triangle _ _ _).trans_lt (by linarith [mem_ball.mp close])

end Hilbert16.CleanRoom.OrdinaryPacketLimit

namespace Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {ready : PreparedRawReady LaterWords Y} {v : Space (n + k) → ℝ}
  (read : (PreparedState.initial (A := B) ready).Reading v)
  (L : OrdinaryPacketLimit (read.next.fields read.slot))

/-- The selected formula keeps its ordinary limit at points whose free
inputs are those of the selected reference. Source: `04-calculus.tex:197–205,561–586`;
`05-elimination.tex:60–67,737–748`. -/
theorem tendsto_frozen (x : ℕ → Space (n + k)) (clock : ℕ → ℕ) (grows : StrictMono clock)
    (ordinary : Tendsto (fun a => packetOrdinaryInput (x a)) atTop (𝓝 b))
    (free : ∀ a, packetFreeInput (x a) = packetFreeInput (B.point (clock a))) :
    Tendsto (fun a => v (x a)) atTop (𝓝 (L.value b)) := by
  exact Hilbert16.CleanRoom.OrdinaryPacketLimit.tendsto_of_frozen L
    read.restriction read.value_on_result x clock grows ordinary free

/-- The signed coefficient identifies the limiting real value at the
base of the prepared field. Source: `04-calculus.tex:197–205,561–586`. -/
theorem limit_value_of_coefficient {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ((read.next.fields read.slot).core.tree.array true).coeff 0 = realCoefficientGerm g an) :
    L.value b = g b := by
  have same := (L.zero_coefficient true).symm.trans coeff
  have germ : ((fun t => (L.value t : ℂ)) : Germ (𝓝 b) ℂ) = (fun t => (g t : ℂ)) :=
    congrArg Subtype.val same
  exact Complex.ofReal_injective (Germ.coe_eq.mp germ).self_of_nhds

#print axioms tendsto_frozen
#print axioms limit_value_of_coefficient

end Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading
