import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirectBoth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Transport of a calibrated monomial and its direct derivative -/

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
open private selector_fderiv from Hilbert16.CleanRoom.RetainedCoordinates

/-- Only scale functions and independent coordinates are needed
to transport a promotion. Later exposed ordinary variables are
allowed in front of the old ordinary block.
Source: `05-elimination.tex:103–155,233–269,345–378,836–849`. -/
structure ScheduledWidthProjection (E D : ScheduledPreparedEndpoint source) where
  node : Fin E.m ↪o Fin D.m
  ordinary : Fin E.n ↪o Fin D.n
  free : Fin E.k ↪o Fin D.k
  moves : Tendsto (select ordinary free) D.sourceFilter E.sourceFilter
  scales : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, ∀ i,
    D.field.scale y (node i) = E.field.scale (select ordinary free y) i

namespace ScheduledWidthProjection

variable (U : ScheduledWidthProjection E D)

def input := select U.ordinary U.free
def entry := selectIndex U.ordinary U.free

theorem injective : Function.Injective U.entry :=
  selectIndex_injective U.ordinary.injective U.free.injective

theorem value (ν : FlagExponent E.m) :
    ∀ᶠ x in D.sourceFilter, D.field.monomial (raiseExponent U.node ν) =ᶠ[𝓝 x]
      E.field.monomial ν ∘ U.input := by
  filter_upwards [U.scales] with x h
  filter_upwards [h] with y eq
  simp only [Function.comp_apply, RealPacketField.monomial, raiseExponent,
    exponentCoordinates_ofCoordinates, extendScaleCoefficient_sum, eq, input]

variable {r : Space E.n → ℝ}

theorem ratio (form : ScheduledRatio r) : ScheduledRatio (fun x : Space D.n => r (x ∘ U.ordinary)) := by
  cases form with
  | thickness c j => exact .thickness c (U.ordinary j)
  | promotion sign c v =>
    have eq (x : Space D.n) : ∑ j, v j * (x ∘ U.ordinary) j =
        ∑ j, extendScaleCoefficient U.ordinary v j * x j := by
      rw [extendScaleCoefficient_sum]
      rfl
    simp only [eq]
    exact .promotion sign c _

theorem independent (old : ∀ x y, (∀ i : Fin E.n, i.val + 1 < E.n → x i = y i) → r x = r y)
    (x y : Space D.n) (eq : ∀ i : Fin D.n, i.val + 1 < D.n → x i = y i) :
    r (x ∘ U.ordinary) = r (y ∘ U.ordinary) := by
  apply old
  intro i hi
  let j : Fin E.n := ⟨i.val+1, hi⟩
  have lt : (U.ordinary i).val < (U.ordinary j).val := U.ordinary.strictMono (show i < j from Nat.lt_succ_self _)
  exact eq (U.ordinary i) (Nat.lt_of_le_of_lt lt (U.ordinary j).isLt)

theorem amplitude (ν : FlagExponent E.m) (r : Space E.n → ℝ) :
    ∀ᶠ x in D.sourceFilter, ScheduledRatio.amplitude D (raiseExponent U.node ν)
      (fun z => r (z ∘ U.ordinary)) =ᶠ[𝓝 x] ScheduledRatio.amplitude E ν r ∘ U.input := by
  filter_upwards [U.value ν] with x h
  filter_upwards [h] with y eq
  have ord : packetOrdinaryInput (U.input y) = packetOrdinaryInput y ∘ U.ordinary :=
    funext fun i => select_ordinary _ _ _ i
  rw [ScheduledRatio.amplitude, Function.comp_apply, ScheduledRatio.amplitude, ord, eq]
  rfl

theorem direct {ν : FlagExponent E.m} {ξ : Fin (E.n+E.k)} {c : ℝ}
    (bound : ∀ᶠ x in E.sourceFilter, c * E.field.monomial ν x ≤
      |fderiv ℝ (ScheduledRatio.amplitude E ν r) x (Pi.single ξ 1)|) :
    ∀ᶠ x in D.sourceFilter, c * D.field.monomial (raiseExponent U.node ν) x ≤
      |fderiv ℝ (ScheduledRatio.amplitude D (raiseExponent U.node ν) (fun z => r (z ∘ U.ordinary))) x
        (Pi.single (U.entry ξ) 1)| := by
  filter_upwards [U.value ν, U.amplitude ν r, U.moves.eventually bound] with x eq germ h
  rw [eq.self_of_nhds, germ.fderiv_eq]
  have v := selector_fderiv U.injective (ScheduledRatio.amplitude E ν r) x ξ
  exact h.trans_eq (congrArg (fun t : ℝ => |t|) v.symm)

end ScheduledWidthProjection

#print axioms ScheduledWidthProjection.injective
#print axioms ScheduledWidthProjection.value
#print axioms ScheduledWidthProjection.ratio
#print axioms ScheduledWidthProjection.independent
#print axioms ScheduledWidthProjection.amplitude
#print axioms ScheduledWidthProjection.direct

end Hilbert16.CleanRoom.Route
