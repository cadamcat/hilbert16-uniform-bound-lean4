import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Transporting the monomial losses to the independent chart -/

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

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

variable {w : Fin (E.d+1)} {extra : ℕ} (X : ScheduledTransverseInput E D w extra)

namespace ScheduledTransverseInput

theorem on_monomials :
    ∀ᶠ x in D.sourceFilter, ∀ γ : Space E.m,
      monomialValue D.field (extendScaleCoefficient X.node γ) x =
        monomialValue E.field γ (X.input x) := by
  filter_upwards [X.reads] with x hx γ
  simp only [monomialValue, extendScaleCoefficient_sum]
  exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
    congrArg (γ j * ·) (hx.self_of_nhds.2.1 j))

theorem negative {γ : Space E.m}
    (neg : exponentOfCoordinates D.m (extendScaleCoefficient X.node γ) < 0) :
    exponentOfCoordinates E.m γ < 0 := by
  apply (raiseExponent_strictMono X.node).lt_iff_lt.mp
  change raiseExponent X.node _ < raiseExponentAdd X.node 0
  rwa [map_zero, raiseExponent, exponentCoordinates_ofCoordinates]

/-- At the opened input the old negative powers retain their
two-sided comparisons against the lifted width. No comparison at
a separately displaced trial background is needed.
Source: `05-elimination.tex:264–281,283–317`. -/
theorem moderate {γ : Space E.m} {ν : FlagExponent E.m}
    (old : E.SourceModerate (-γ) (exponentCoordinates E.m ν)) :
    D.SourceModerate (-(extendScaleCoefficient X.node γ))
      (exponentCoordinates D.m (raiseExponent X.node ν)) := by
  obtain ⟨N, both⟩ := old
  refine ⟨N, ?_⟩
  filter_upwards [X.on_monomials, (X.maps.tendsto_source X.strict).eventually both] with x h bound
  have inv : monomialValue D.field (-(extendScaleCoefficient X.node γ)) x =
      monomialValue E.field (-γ) (X.input x) :=
    (Factors.exponential_neg _ _).trans ((congrArg Inv.inv (h γ)).trans
      (Factors.exponential_neg _ _).symm)
  rw [raiseExponent, exponentCoordinates_ofCoordinates, inv, h]
  exact bound

#print axioms on_monomials
#print axioms negative
#print axioms moderate

end ScheduledTransverseInput

end Hilbert16.CleanRoom.Route
