import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactEquations
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RegularSlot
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact elimination up to the visible center call -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space (n+1)} {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b}
  {B : PacketRegimeWitness (Y 0).core}

/-- The chosen exact direction, its normalization and the visible
center all belong to one calculation starting at the same chart.
Source: `05-elimination.tex:687–759`. -/
structure ScheduledExactVisibleCenter (H : ScheduledPreparedChain source free Y B) (p : ℕ) where
  high : 1 < p
  slots : Fin (d+1+1) → RealPacketField Tag F (n+1) (Fin.append (0 : Space n) (0 : Space 1))
  anchors : PacketRegimeWitness (slots 0).core
  chain : ScheduledPreparedChain source free slots anchors
  through : chain.Through
  graph : chain.endpoint.GraphRecipe
  initial : chain.initial = H.initial
  uncut : H.endpoint.NoCut → chain.endpoint.NoCut
  germ : Space (n+1) → ℝ
  analytic : AnalyticAt ℝ germ (Fin.append (0 : Space n) (0 : Space 1))
  coefficient : ∀ side, ((slots (Fin.last (d+1))).core.tree.array side).coeff 0 =
    realCoefficientGerm germ analytic
  lower : ∀ j < p, iteratedFDeriv ℝ j germ (Fin.append 0 0) (fun _ => Pi.single (Fin.last n) 1) = 0
  top : iteratedFDeriv ℝ p germ (Fin.append 0 0) (fun _ => Pi.single (Fin.last n) 1) ≠ 0
  zeros : ∀ a, (slots (Fin.last (d+1))).value (anchors.point a) = 0
  weights : Space m
  normalization : ∀ x ∈ (slots 0).core.realDomain,
    (slots (Fin.last (d+1))).value x = (slots 0).value x * Real.exp (∑ j, weights j * (slots 0).scale x j)
  sum : ScheduledEvenCenter chain (Fin.last (d+1)) p p.factorial
  call : sum.VisibleCall
  exactData : call.ExactData

namespace ScheduledExactVisibleCenter

variable {H : ScheduledPreparedChain source free Y B} {p : ℕ} (C : ScheduledExactVisibleCenter H p)

/-- The selected lower-dimensional chart retains the recipe. Its
visible scalar is nonnegative and vanishes in the limit.
Source: `05-elimination.tex:737–759`. -/
theorem lower_data :
    C.call.lower.n = n ∧ C.call.lower.GraphRecipe ∧ C.call.lower.chain.initial = H.initial ∧
    let values := fun a => (C.call.lower.slots C.call.slot).value (C.call.lower.anchors.point a)
    Visible C.call.width values ∧ (∀ a, 0 ≤ values a) ∧ Tendsto values atTop (𝓝 0) := by
  obtain ⟨nonnegative, tends⟩ := C.sum.nonnegative_tends_zero
    (fun _ pos le => Nat.dvd_factorial pos le) (Nat.factorial_pos p) C.analytic C.coefficient C.lower
  exact ⟨rfl, C.call.lower_graph C.graph, C.call.lower_initial.trans C.initial, C.call.lower_visible C.exactData,
    fun a => nonnegative (C.call.selected a), tends.comp C.call.strict.tendsto_atTop⟩

end ScheduledExactVisibleCenter

/-- Order one gives an exact chart. At higher order, select the
vanishing transverse samples before restricting if they are cofinal.
Otherwise the Taylor interval supplies a visible even sum at the
actual transverse floor.
Source: `04-calculus.tex:197–241,1089–1137`, `05-elimination.tex:618–628,687–759`. -/
theorem ScheduledPreparedRouteLaws.exact_exit_or_visible_center (laws : ScheduledPreparedRouteLaws source)
    (H : ScheduledPreparedChain source free Y B) (through : H.Through) (graph : H.endpoint.GraphRecipe)
    (rootZero : ∀ a, P.value (A.point a) = 0) (dimension : n+1 ≤ n₀)
    (p : ℕ) (order : ScheduledLeadingOrder H.endpoint p) :
    Nonempty (ExactZeroChart P A) ∨
    (∃ J : ScheduledPreparedEndpoint source,
      J.n = n ∧ J.chain.Through ∧ J.GraphRecipe ∧ J.chain.initial = H.initial ∧
        (H.endpoint.NoCut → J.NoCut)) ∨
    Nonempty (ScheduledExactVisibleCenter H p) := by
  have hp : 0 < p := by
    obtain ⟨_, _, _, positive, _⟩ := order
    exact positive
  obtain ⟨Z, D, J, g, an, factor, hit, recipe, init, uncut, zeros, coeff, lower, top, relation, α, normalized⟩ :=
    scheduled_normalized_last_direction_with_scale H through graph rootZero laws.formation p order
  let i := Fin.last (d+1)
  by_cases simple : p = 1
  · subst p
    have base : g (Fin.append 0 0) = 0 := by
      simpa only [iteratedFDeriv_zero_apply] using lower 0 hp
    have slope : fderiv ℝ g (Fin.append 0 0) (Pi.single (Fin.last n) 1) ≠ 0 := by
      simpa only [iteratedFDeriv_one_apply] using top
    have regular := Stage.regular_slot Z i an coeff base slope
    obtain ⟨step⟩ := laws.solves J (fun _ : Fin 1 => i) regular
    obtain ⟨s, strict, branchHit, _⟩ :=
      J.through_implicit_tail step hit (Eventually.of_forall fun a _ => zeros a)
    let K := (J.implicit (fun _ : Fin 1 => i) J.solverReady regular step).subsequence s strict
    refine Or.inl ⟨K.exactChart branchHit ((Nat.le_succ n).trans dimension) ?_⟩
    apply zero_data_of_vanishes_on_room (step.slots 0) (step.ready.1 0) step.regime
    intro x hx
    have solved := step.equation_zero 0 x hx
    refine (step.slot_value 0 x hx).trans ?_
    rw [relation _ ((step.scalarMap 0).admissible x hx)]
    exact (congrArg (factor ((step.scalarMap 0).map x) * ·) solved).trans (mul_zero _)
  have high : 1 < p := by omega
  have preceding := lower (p-1) (by omega)
  by_cases freq : ∃ᶠ a in atTop, ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Z i).value
      (D.point a) = 0
  · have next : iteratedFDeriv ℝ (p-1+1) g (Fin.append 0 0) (fun _ => Pi.single (Fin.last n) 1) ≠ 0 := by
      rw [show p-1+1 = p by omega]
      exact top
    obtain ⟨s, grows, C, t, strict, exactHit, good, initial, _⟩ :=
      J.derivative_section_of_frequent_zero laws recipe hit rootZero i (p-1) an coeff preceding next freq
    refine Or.inr (Or.inl ⟨(C.history.subsequence t strict).endpoint, rfl, exactHit, good, initial.trans init, ?_⟩)
    intro h
    simp only [ScheduledDerivativeSection.history, ScheduledDerivativeSection.ambient,
      ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
      ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
    exact ⟨⟨⟨⟨uncut h, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  obtain ⟨sum⟩ := laws.even_center J i p p.factorial high an coeff preceding top
  obtain ⟨call, exactData⟩ := sum.visible_call high (fun _ pos le => Nat.dvd_factorial pos le) (Nat.factorial_pos p)
    an coeff preceding top zeros (not_frequently.mp freq)
  exact Or.inr (Or.inr ⟨⟨high, Z, D, J, hit, recipe, init, uncut, g, an, coeff, lower, top, zeros, α, normalized,
    sum, call, exactData⟩⟩)

#print axioms ScheduledExactVisibleCenter.lower_data
#print axioms ScheduledPreparedRouteLaws.exact_exit_or_visible_center

end Hilbert16.CleanRoom.Route
