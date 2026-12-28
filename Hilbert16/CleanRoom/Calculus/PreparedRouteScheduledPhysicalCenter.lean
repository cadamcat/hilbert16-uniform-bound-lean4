import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterVisibility
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterInterval
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Taylor control on the scheduled derivative section -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}
variable {H : ScheduledPreparedChain source free Y B} {i : Fin (d+1)} {p l : ℕ}
  (C : ScheduledEvenCenter H i p l)

/-- The selected graph and its original hit determine a Taylor interval
on which the next derivative is bounded. The center samples are the
actual lower even sums on this same sequence.
Source: `04-calculus.tex:197–205,356–402,561–586`, `05-elimination.tex:737–784`. -/
theorem physical_line {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0) :
    ∃ (N : ℕ) (line : PreparedCenterLine (Y i) (H.endpoint.slotRegime i) (Fin.last n) p l
      (fun a => C.samples (a + N))),
      line.clock = C.clock ∘ (fun a => a + N) ∧ line.center = C.centerInput ∘ (fun a => a + N) := by
  let z := Fin.last n
  let Q := Y i
  let W := H.endpoint.slotRegime i
  have cut := H.rawReady.2.2.1 i
  have law := H.rawReady.1.complex i
  have read : EqOn Q.value Q.value Q.core.realDomain := fun _ _ => rfl
  obtain ⟨small, interval⟩ := C.center_line_near
  have ordinary : Tendsto (fun a => packetOrdinaryInput (C.centerInput a)) atTop
      (𝓝 (Fin.append b u)) := C.center.input_limits.2
  let c := iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single z 1)
  have hc : c ≠ 0 := top
  have limitTop : Tendsto (fun a => ambientJet (List.replicate p (Fin.castAdd k z))
      Q.value (C.centerInput a)) atTop (𝓝 c) :=
    Route.selected_directional_jet_tendsto_frozen (B := B) law cut read (H.solverReady.2.1 i)
      an coeff z p C.centerInput C.clock C.strict ordinary
      (fun a => funext (C.centerInput_free a))
  obtain ⟨next, nextLaw, nextCut, nextRead, nextPos, _⟩ :=
    Route.exists_selected_independent_jet law cut read (H.solverReady.2.1 i) (List.replicate (p + 1) (Fin.castAdd k z))
  have bounded := boundedNear_of_restriction (A := B) nextCut nextRead nextLaw nextPos
  obtain ⟨r, M, hr, _, near⟩ := bounded
  obtain ⟨s, hs, room⟩ := Metric.isOpen_iff.mp Q.core.ordinaryDomain_open _ Q.core.ordinary_contains
  have all : ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (C.centerDisplacement a),
      let x := coordinateLine (Fin.castAdd k z) (C.centerInput a) 1 t
      x ∈ Q.core.realDomain ∧ |ambientJet (List.replicate (p + 1) (Fin.castAdd k z)) Q.value x| ≤ M := by
    filter_upwards [interval (min r s) (lt_min hr hs), C.strict.tendsto_atTop.eventually near] with a h near t ht
    let x := coordinateLine (Fin.castAdd k z) (C.centerInput a) 1 t
    have there : packetOrdinaryInput x ∈ ball (Fin.append b u) (min r s) := h t ht
    have freeEq : packetFreeInput x = packetFreeInput (B.point (C.clock a)) := C.center_line_free a t
    have freeMem : packetFreeInput (B.point (C.clock a)) ∈ Q.core.freeDomain :=
      ((Q.core.real_domain_product _).mp (W.admissible (C.clock a))).2
    have atFree : packetFreeInput x ∈ Q.core.freeDomain := by
      rwa [freeEq]
    have hx : x ∈ Q.core.realDomain := (Q.core.real_domain_product x).mpr
      ⟨room (ball_subset_ball (min_le_right _ _) there), atFree⟩
    refine ⟨hx, ?_⟩
    have exactInput : Fin.append (packetOrdinaryInput x) (packetFreeInput (B.point (C.clock a))) = x := by
      rw [← freeEq]
      exact Fin.append_castAdd_natAdd
    have bound := near (packetOrdinaryInput x) (ball_subset_ball (min_le_left _ _) there)
    change |ambientJet (List.replicate (p + 1) (Fin.castAdd k z)) Q.value
      (Fin.append (packetOrdinaryInput x) (packetFreeInput (B.point (C.clock a))))| ≤ M at bound
    rw [exactInput] at bound
    exact bound
  obtain ⟨N, all⟩ := eventually_atTop.mp all
  let shift (a : ℕ) := a + N
  have strict : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
  have members (a : ℕ) := all (shift a) (Nat.le_add_left _ _)
  refine ⟨N, ⟨C.clock ∘ shift, C.strict.comp strict, C.centerInput ∘ shift,
    C.centerDisplacement ∘ shift, fun a => C.center_line_hit (shift a),
    small.comp strict.tendsto_atTop, fun a t ht => (members a t ht).1,
    ⟨M, Eventually.of_forall fun a t ht => (members a t ht).2⟩,
    fun a => C.centerInput_gap (shift a), ⟨c, hc, limitTop.comp strict.tendsto_atTop⟩, ?_⟩, rfl, rfl⟩
  intro a
  have sample := C.read_sum _ (C.center.step.regime.admissible (a + N))
  simp only [eval_centerSum, eval_iterate_deriv, PacketFormula.eval, Function.comp_apply, shift]
  exact sample

#print axioms physical_line

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter
