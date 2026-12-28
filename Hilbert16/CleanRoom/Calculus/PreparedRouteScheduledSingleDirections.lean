import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleIndices
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSinglePack
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseDifferential
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The derivative of the retained scalar graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledRatioGraph

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest ContinuousLinearMap

open private ScheduledTransverseInput.projected_derivative from
  Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseDifferential

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (G : ScheduledRatioGraph D w ν r)
  (p : ScheduledPreparedRetention E D) (z : Fin E.n)

def push (x : Space (G.result.n+G.result.k)) :=
  fderiv ℝ G.chart.map x ∘L G.pack p z

theorem retained_derivative {x : Space (G.result.n+G.result.k)}
    (hx : x ∈ G.result.field.core.realDomain) (v : Space (E.n+E.k))
    (j : Fin (G.result.n+G.result.k)) :
    G.push p z x v (G.retainedIndex j) = G.pack p z v j := by
  obtain ⟨i, hi⟩ := G.position
  have smooth : AnalyticAt ℝ G.chart.map x := G.result.position_analytic hi _ hx
  have near : ∀ᶠ y in 𝓝 x, y ∈ G.result.field.core.realDomain :=
    G.result.field.core.realDomain_open.mem_nhds hx
  exact ScheduledTransverseInput.projected_derivative _ _ _ smooth.differentiableAt
    (near.mono fun y hy => G.retained y hy j) _

variable {ξ : Fin (D.n+D.k)}

theorem push_retained (pass : p.Passive) (last : z.val+1 = E.n)
    {x : Space (G.result.n+G.result.k)} (hx : x ∈ G.result.field.core.realDomain)
    (v : Space (E.n+E.k)) (i : Fin (E.n+E.k)) (ne : i ≠ Fin.castAdd E.k z) :
    G.push p z x v (p.position i) = v i := by
  obtain ⟨j, eq⟩ := G.covered p z pass last _ (p.position_injective.ne ne)
  exact (congrArg (G.push p z x v) eq.symm).trans
    ((G.retained_derivative p z hx v j).trans (G.pack_retained p z v j i eq))

theorem push_column (pass : p.Passive) (last : z.val+1 = E.n)
    (balance : D.n+D.k = E.n+E.k+1) (fresh : ξ ∉ range p.position)
    {x : Space (G.result.n+G.result.k)} (hx : x ∈ G.result.field.core.realDomain)
    (i : Fin (D.n+D.k)) (ne : i ≠ p.position (Fin.castAdd E.k z)) :
    G.push p z x (Pi.single (Fin.castAdd E.k z) 1) i = (Pi.single ξ (1:ℝ) : Space (D.n+D.k)) i := by
  by_cases old : i ∈ range p.position
  · obtain ⟨j, rfl⟩ := old
    have left : j ≠ Fin.castAdd E.k z := fun eq => ne (congrArg p.position eq)
    have right : p.position j ≠ ξ := fun eq => fresh ⟨j, eq⟩
    rw [G.push_retained p z pass last hx _ j left, Pi.single_eq_of_ne left, Pi.single_eq_of_ne right]
  obtain rfl := only_extra p balance fresh i old
  obtain ⟨j, eq⟩ := G.covered p z pass last i ne
  have h : G.retainedIndex j ∉ range p.position := eq.symm ▸ old
  rw [Pi.single_eq_same, ← eq, G.retained_derivative p z hx, G.pack_fresh p z _ _ h, Pi.single_eq_same]

#print axioms retained_derivative
#print axioms push_retained
#print axioms push_column

end Hilbert16.CleanRoom.Route.ScheduledRatioGraph
