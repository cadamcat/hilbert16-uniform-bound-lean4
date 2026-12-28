import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterInterval
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixSlot
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The even sum on the physical center product -/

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

open Hilbert16.FlagSequences


def total (x : Space (n+1+k)) :=
  ∑ j ∈ Finset.range (p-1),
    ambientJet (List.replicate j (Fin.castAdd k (Fin.last n))) (Y i).value x ^
      (2 * (l / (p-j)))

theorem total_read (x : Space (n+1+k))
    (hx : x ∈ C.center.ambient.endpoint.field.core.realDomain) :
    (C.center.ambient.endpoint.slots (Fin.last (d+1)).castSucc).value x =
      total (Y := Y) (i := i) (p := p) (l := l) x := by
  have inside : x ∈ (C.sum.stored 0).core.realDomain := C.center.read.storedMap.admissible x hx
  refine (C.center.read.stored_old_value (Fin.last (d+1)) hx).trans ?_
  rw [C.sum.stored_result_value inside]
  simp only [value, eval_centerSum, eval_iterate_deriv, PacketFormula.eval, total]

def centerSum (x : Space (E.n+E.k)) :=
  total (Y := Y) (i := i) (p := p) (l := l) (R.mark.input x)

theorem center_slot (uncut : E.NoCut) :
    ∃ h : Fin (E.d+1), ∀ᶠ x in E.sourceFilter, ∀ᶠ y in 𝓝 x,
      (E.slots h).value y = R.centerSum y := by
  let j : Fin (C.center.ambient.endpoint.d+1) := (Fin.last (d+1)).castSucc
  obtain ⟨h, read⟩ := E.chain.suffix_slot R.position R.member (R.paired.slot j)
  have maps := (E.chain.suffix_balls uncut R.position R.member).tendsto_source R.position.strict
  refine ⟨h, ?_⟩
  filter_upwards [uncut.source_inside, maps.eventually R.readings] with x hx germ
  have an := (E.position_analytic R.member x hx).continuousAt
  filter_upwards [E.field.core.realDomain_open.mem_nhds hx, an.eventually germ] with y hy on
  exact (read _ hy).trans ((on.value j).trans (total_read (C := C) _ on.original))

theorem center_sum_hit (a : ℕ) :
    R.centerSum (E.anchors.point a) = scheduledSamples V.lower V.slot (R.clock a) := by
  have eq : R.mark.input (E.anchors.point a) = C.centerInput (V.selected (R.clock a)) :=
    (R.center a).trans (congrFun V.center _)
  rw [centerSum, eq]
  exact (C.read_sum _ (C.center.step.regime.admissible _)).symm

/-- Leading normalization of the even sum controls all its
ordinary variations, allowing the inserted free records to move.
Source: `05-elimination.tex:737–767`. -/
theorem center_unit_limit (formation : ScheduledPreparedFormationOn source) (uncut : E.NoCut)
    (hl : 0 < l) (h : Fin (E.d+1)) (ν : FlagExponent E.m)
    (read : ∀ᶠ x in E.sourceFilter, (E.slots h).value x = R.centerSum x)
    (first : FirstPairedExponent (E.slots h).core ν)
    {g : Space E.n → ℝ} (an : AnalyticAt ℝ g E.b)
    (coeff : ((E.slots h).core.tree.array true).coeff ν = realCoefficientGerm g an) :
    Tendsto (fun x => R.centerSum x / preparedCenterRoot E.field ν l x ^ (2*l))
      E.sourceFilter (𝓝 (g E.b)) := by
  obtain ⟨out, pos, order⟩ := formation.leading_read E h ν first
  obtain ⟨L⟩ := out.ordinary_limit pos
  have same := (L.zero_coefficient true).symm.trans ((order true).trans coeff)
  have eq : L.value E.b = g E.b :=
    Complex.ofReal_injective (Germ.coe_eq.mp (congrArg Subtype.val same)).self_of_nhds
  have limit := uncut.operand_limit out L
  rw [eq] at limit
  refine limit.congr' ?_
  filter_upwards [read] with x hx
  rw [← hx, prepared_centerRoot_power _ _ hl]
  simp only [value, PacketFormula.eval, ScheduledPreparedEndpoint.field,
    RealPacketField.monomial, div_eq_mul_inv, ← Real.exp_neg, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, neg_neg]

#print axioms total_read
#print axioms center_slot
#print axioms center_sum_hit
#print axioms center_unit_limit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
