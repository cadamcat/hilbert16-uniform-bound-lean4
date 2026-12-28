import Mathlib.Analysis.Analytic.Uniqueness
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryCoefficientZero
import Hilbert16.Blueprint.Systems
/-! # A zero ordinary germ vanishes throughout a contained convex ordinary room. -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A zero ordinary germ vanishes throughout a contained convex ordinary room.
Reuse OrdinaryCoefficient.eventually_zero_nhds; restrict A.analytic to the
larger room, use larger_convex.isPreconnected and the germ point's membership,
then apply the analytic identity principle from an eventual zero neighborhood.
Source: 03-separation.tex:1225–1238; 04-calculus.tex:90–158,337–346. -/
theorem ordinaryCoefficient_zero_on_room {n : ℕ} {b : Space n} {c : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) (V : OrdinaryRoom n b)
    (hV : V.larger ⊆ A.domain) (hc : c = 0) :
    Set.EqOn A.value (fun _ => (0 : ℂ)) V.larger := by
  have hzero := A.eventually_zero_nhds hc
  have hanalytic : AnalyticOnNhd ℂ A.value V.larger := A.analytic.mono hV
  have hbase : (fun j => (b j : ℂ)) ∈ V.larger :=
    V.closure_inside (subset_closure V.contains_germ)
  exact hanalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    V.larger_convex.isPreconnected hbase hzero

end Hilbert16.ExponentialMonomial
