import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSides
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFiberCurve
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFrontLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayHeldJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.Retest.PrefixSupport
/-! # The physical line derivatives in the old variables -/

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

open Hilbert16.FlagSequences ScheduledComparedLift

variable {R} {D : ScheduledPreparedEndpoint source} {extra order target : ℕ}
  {X : ScheduledTransverseInput R.position.before D (R.paired.slot V.widthSlot) extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D R.position X ν r s order target)



variable (j : Fin D.n) (a : Fin L.result.n)

private theorem curve_component {N M : ℕ} (f : ℝ → Space N) (g : ℝ → Space M)
    (an : AnalyticAt ℝ f 0) (ag : AnalyticAt ℝ g 0) (ξ : Fin N) (ζ : Fin M)
    (read : ∀ i, i ≠ ξ → ∃ j, j ≠ ζ ∧ ∀ᶠ t in 𝓝 (0 : ℝ), f t i = g t j)
    (q : ℕ) {W : ℝ} (pos : 0 ≤ W)
    (bound : ‖iteratedDeriv q g 0 - iteratedDeriv q g 0 ζ • (Pi.single ζ 1 : Space M)‖ ≤ W) :
    ‖iteratedDeriv q f 0 - iteratedDeriv q f 0 ξ • (Pi.single ξ 1 : Space N)‖ ≤ W := by
  refine (pi_norm_le_iff_of_nonneg pos).mpr fun i => ?_
  rw [Pi.sub_apply, Pi.smul_apply]
  by_cases eq : i = ξ
  · rw [eq, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self, norm_zero]
    exact pos
  obtain ⟨j, ne, h⟩ := read i eq
  have pay := (pi_norm_le_iff_of_nonneg pos).mp bound j
  rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne ne, smul_zero, sub_zero] at pay
  have same : iteratedDeriv q f 0 i = iteratedDeriv q g 0 j := by
    let A : Space N →L[ℝ] ℝ := .proj i
    let B : Space M →L[ℝ] ℝ := .proj j
    have e : A ∘ f =ᶠ[𝓝 0] B ∘ g := h
    exact (iteratedDeriv_linear_postcomp f A q an.contDiffAt).symm.trans
      ((e.iteratedDeriv_eq q).trans (iteratedDeriv_linear_postcomp g B q ag.contDiffAt))
  rw [Pi.single_eq_of_ne eq, smul_zero, sub_zero, same]
  exact pay

def upperLine (x : Space (L.result.n+L.result.k)) : ℝ → Space (n+1+k) :=
  R.paired.project ∘ L.physical ∘ L.lineAt a x

theorem upper_smooth :
    ∀ᶠ x in L.result.sourceFilter, AnalyticAt ℝ (upperLine (R := R) L a x) 0 := by
  filter_upwards [L.physical_smooth] with x smooth
  have an : AnalyticAt ℝ L.physical (L.lineAt a x 0) := by rwa [lineAt_zero]
  rw [upperLine, R.paired.project_eq]
  exact ((coordinateSelector R.paired.position).analyticAt _).comp
    (an.comp (L.lineAt_analytic a x))

theorem upper_rows (early : j.val < extra) {x : Space (L.result.n+L.result.k)}
    (hx : x ∈ L.result.field.core.realDomain) :
    ∀ i : Fin (n+1+k), i ≠ Fin.castAdd k (Fin.last n) →
      ∃ l, l ≠ Fin.castAdd D.k X.axis ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
        upperLine (R := R) L a x t i = L.held j a x t l := by
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), L.lineAt a x t ∈ L.result.field.core.realDomain := by
    apply (L.lineAt_analytic a x).continuousAt.eventually
    rw [lineAt_zero]
    exact L.result.field.core.realDomain_open.mem_nhds hx
  intro i ne
  induction i using Fin.addCases with
  | left i =>
    have off : i ≠ Fin.last n := fun h => ne (congrArg (Fin.castAdd k) h)
    have lt := Fin.val_ne_of_ne off
    rw [Fin.val_last] at lt
    have shift := R.passive.1 i
    change (R.paired.ordinary i).val = R.position.before.n - (n+1) + i.val at shift
    have le : C.center.ambient.endpoint.n ≤ R.position.before.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding R.paired.ordinary
    change n+1 ≤ R.position.before.n at le
    have small : (R.paired.ordinary i).val + 1 < R.position.before.n := by omega
    let l := shifted X (R.paired.ordinary i)
    have hl : l.val = extra + (R.paired.ordinary i).val := rfl
    have axis := X.last
    have size := X.size
    refine ⟨Fin.castAdd D.k l, fun eq => ?_, ?_⟩
    · have h := congrArg Fin.val (Fin.castAdd_inj.mp eq)
      omega
    filter_upwards [near] with t ht
    have other : l ≠ j := by intro h; rw [h] at hl; omega
    rw [L.held_other j a _ _ _ (mt Fin.castAdd_inj.mp other)]
    erw [upperLine, Function.comp_apply, ScheduledPreparedRetention.project, Fin.append_left]
    exact X.ordinary _ (L.complete.admissible _ ht) _ _ small hl
  | right i =>
    let l := Fin.natAdd D.n (X.free (R.paired.free i))
    have other (k : Fin D.n) : l ≠ Fin.castAdd D.k k := by
      simp only [l, Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      omega
    refine ⟨l, other _, ?_⟩
    filter_upwards [near] with t ht
    rw [L.held_other j a _ _ _ (other _)]
    erw [upperLine, Function.comp_apply, ScheduledPreparedRetention.project, Fin.append_right]
    exact X.free_input _ (L.complete.admissible _ ht) _

theorem upper_jets (one : extra = 1) (first : j.val = 0) (align : j.val = a.val) :
    ∀ᶠ x in L.result.sourceFilter, ∀ q, 0 < q → q ≤ order →
      let v := iteratedDeriv q (upperLine (R := R) L a x) 0
      let ξ := Fin.castAdd k (Fin.last n)
      ‖v - v ξ • (Pi.single ξ 1 : Space (n+1+k))‖ ≤ monomialValue L.result.field L.pair.width x ^ target := by
  filter_upwards [upper_smooth (R := R) L a, L.pair.uncut.source_inside,
    L.held_jets j a R.member one first align] with x an hx jets q hq h
  exact curve_component _ _ an (L.held_analytic j a _ hx) _ _ (upper_rows (R := R) L j a
    (by omega) hx) q (pow_pos (Real.exp_pos _) _).le (jets q hq h)

#print axioms upper_smooth
#print axioms upper_rows
#print axioms upper_jets

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
