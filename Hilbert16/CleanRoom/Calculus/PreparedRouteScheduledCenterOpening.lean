import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Opening the lower visible monomial on the common physical chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

/-- For the exact call the even sum bounds the transverse coordinate
in powers of the lower monomial. Use its actual visible unit to
choose the limiting ratio and then recalibrate at the physical point.
Source: `05-elimination.tex:233–269,387–400,737–767`. -/
theorem fit_of_unit (exactData : V.ExactData) (formation : ScheduledPreparedFormationOn source) (family : ScheduledRetestFamily E)
    (graph : E.GraphRecipe) (uncut : E.NoCut) (high : 1 < p) (hl : 0 < l)
    (h : Fin (E.d + 1)) (hits : ∀ a, scheduledSamples E h a = scheduledSamples V.lower V.slot (R.clock a))
    (small : Tendsto (scheduledSamples V.lower V.slot) atTop (𝓝 0))
    (ν : FlagExponent E.m) (first : FirstPairedExponent (E.slots h).core ν)
    {g : Space E.n → ℝ} (an : AnalyticAt ℝ g E.b)
    (coeff : ((E.slots h).core.tree.array true).coeff ν = realCoefficientGerm g an)
    (nonzero : g E.b ≠ 0) :
    0 < ν ∧ ∃ c : ℝ, Nonempty (R.Fit ν c) := by
  have decay : Tendsto (scheduledSamples E h) atTop (𝓝 0) :=
    (small.comp R.strict.tendsto_atTop).congr fun a => (hits a).symm
  obtain ⟨positive, limit⟩ := scheduled_center_unit (D := E) formation h ν l hl first an coeff nonzero decay
  let s (a : ℕ) := preparedCenterRoot E.field ν l (E.anchors.point a)
  let w (a : ℕ) := scheduledSamples V.ambient.endpoint V.widthSlot (R.clock a)
  obtain ⟨K, hK, bound⟩ := exactData.power
  have pay : ∀ᶠ a in atTop, |w a| ^ (2*l) ≤ K * |scheduledSamples E h a| := by
    refine Eventually.of_forall fun a => ?_
    have eq : |w a| = V.width.value (R.clock a) := (V.ambient_width _).symm.trans (exactData.width_eq _).symm
    rw [eq, hits]
    exact bound (R.clock a)
  obtain ⟨t, c, ht, lt⟩ := scheduled_center_ratio s w _ (2*l) (by omega)
    (fun _ => Real.rpow_pos_of_pos (Real.exp_pos _) _) hK pay limit
  exact ⟨positive, c, R.fit formation family graph uncut high hl ν positive t ht c lt⟩

namespace Fit

variable {R} {ν : FlagExponent E.m} {c : ℝ} (U : R.Fit ν c)

abbrev Opening := ScheduledThicknessOpening U.change.result (R.paired.slot V.widthSlot)
  (scheduledWidthExponent U.node ν l) c

theorem open_graph (laws : ScheduledPreparedRouteLaws source) : Nonempty U.Opening :=
  U.current.open_thickness laws _ R.transverse _ U.positive c U.input

theorem through (old : V.ambient.Through) : U.change.result.chain.Through := by
  intro a
  have root : U.change.result.chain.rootMap.map (U.change.result.anchors.point a) =
      V.ambient.rootMap.map (V.ambient.endpoint.anchors.point (R.clock (U.selected a))) :=
    (congrArg R.position.before.chain.rootMap.map (U.points a)).trans
      ((U.read a).map.trans (congrArg C.center.ambient.rootMap.map (R.project_target _)))
  exact root.trans ((old _).trans (congrArg A.point
    (congrFun (U.rootClock.trans (congrArg (fun f => f ∘ U.selected) R.indices)) a).symm))

end Fit

#print axioms fit_of_unit
#print axioms Fit.open_graph
#print axioms Fit.through

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
