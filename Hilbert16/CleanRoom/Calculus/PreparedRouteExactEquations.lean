import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistoryExact
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteZeroBase
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact equations of the selected prepared branch -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

/-- A field identically zero on its real room has zero formal data.
The leading comparison tests each nearby ordinary value at actual
targets. Source: `03-separation.tex:228–253`; `05-elimination.tex:687–690`. -/
theorem zero_data_of_vanishes_on_room {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (Q : RealPacketField Tag F n b) (law : Hilbert16.LocalElimination.ComplexDatumLaw Q.core)
    (W : PacketRegimeWitness Q.core) (zero : ∀ x ∈ Q.core.realDomain, Q.value x = 0) :
    Q.core.tree.array.IsZero := by
  by_contra nz
  obtain ⟨ν, ⟨sg, nonzero⟩, _, paired, limit⟩ := realLeadingSeparation law.choose nz
  obtain ⟨request, _, _, converge⟩ := limit (PacketRequest.nonempty m n k b).some
  let g := Q.core.coefficient true (exponentCoordinates m ν)
  let f := fun t : Space n => g.value (fun j => (t j : ℂ))
  have vanish : f =ᶠ[𝓝 b] (fun _ => 0) := by
    filter_upwards [Target.nearby Q.core W request] with t available
    obtain ⟨s, _, targets, reads⟩ := available
    have norm (a : ℕ) : targets.normalizedValue ν a = 0 := by
      rw [Target.normalized (P := Q), zero _ (targets.point_admissible a), mul_zero, Complex.ofReal_zero]
    have coeff (a : ℕ) : targets.coefficientValue ν a = f t := by
      simp only [PacketTargets.coefficientValue, reads, Fin.append_left, g, f]
    have constant : Tendsto (fun _ : ℕ => -(f t)) atTop (𝓝 0) := by
      simpa only [norm, coeff, zero_sub] using converge targets
    exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds constant)
  have germ : (Q.core.tree.array true).coeff ν = 0 := by
    apply Subtype.ext
    have repr : (f : Germ (𝓝 b) ℂ) = ((Q.core.tree.array true).coeff ν : Germ (𝓝 b) ℂ) :=
      g.coefficient_germ.trans (by rw [exponentOfCoordinates_coordinates])
    rw [← repr]
    exact Germ.coe_eq.mpr vanish
  apply nonzero
  cases sg
  · exact paired.symm.trans germ
  · exact germ

section Square

open Stage

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {later : LaterWordsFamily}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  (step : PreparedRegularStep (@later m n k b) (Stage.system Y idx ready reg) Y B)

/-- Each old equation vanishes at the actual selected graph input.
Source: `04-calculus.tex:210–221,675–687`; `05-elimination.tex:319–332`. -/
theorem JointGrowth.LaterWordsDraft.PreparedRegularStep.equation_at_input_zero
    (x : Space (n + k)) (hx : x ∈ (step.slots 0).core.realDomain) (i : Fin q) :
    (Y (idx i)).value ((step.scalarMap 0).map x) = 0 := by
  have guard := (step.pulled 0).room hx
  have source := step.graph.source_room x guard.1 guard.2
  have inside := step.room.context_room x source _ (step.room.root_room step.branch source)
  have reads : step.room.problem.equation (Fin.append x (step.branch.value x)) =
      fun j => (Y (idx j)).value (realOrdinaryGraphInput x (step.branch.value x)) := by
    rw [step.room.actual_equation]
    funext j
    rw [(system Y idx ready reg).equation_append, equation_value Y idx ready reg j _ inside]
  exact congrFun (reads.symm.trans (step.branch.equation x source)) i

/-- The selected equation slot vanishes throughout its real output room.
Source: `04-calculus.tex:210–221,675–687`; `05-elimination.tex:319–332`. -/
theorem JointGrowth.LaterWordsDraft.PreparedRegularStep.slot_value_zero (i : Fin q)
    (x : Space (n + k)) (hx : x ∈ (step.slots (idx i)).core.realDomain) :
    (step.slots (idx i)).value x = 0 := by
  have room := (step.ready.2.2.2 (idx i)).subset hx
  exact ((step.scalarMap (idx i)).actual_pullback x hx).trans (step.equation_at_input_zero x room i)

/-- The selected regular branch exports an exact chart when its
equations vanish at the old hits and its output vanishes on the room.
Source: `04-calculus.tex:210–221,675–687`; `05-elimination.tex:623–626,723–726,1098–1125`. -/
theorem PreparedChain.exact_of_regular_room_zero {RootTag : Type} {m₀ n₀ k₀ : ℕ}
    {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀} {P : RealPacketField RootTag F₀ n₀ b₀}
    {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
    (H : PreparedChain later source free Y B) (through : H.Through)
    (zero : ∀ᶠ a in atTop, ∀ i, (Y (idx i)).value (B.point a) = 0)
    (vanish : ∀ x ∈ (step.slots 0).core.realDomain, (step.slots 0).value x = 0)
    (dimension : n ≤ n₀) : Nonempty (ExactZeroChart P A) := by
  have formal := zero_data_of_vanishes_on_room (step.slots 0) (step.ready.1 0) step.regime vanish
  obtain ⟨sub, strict, hit⟩ := H.through_implicit_tail step through zero
  exact ⟨((H.implicit idx ready reg step).subsequence sub strict).exactChart hit dimension formal⟩

include step in
/-- The selected graph kills the root scalar when the root factors
through an equation on the actual old chart.
Source: `04-calculus.tex:675–687`; `05-elimination.tex:687–729`. -/
theorem PreparedChain.exact_of_regular_factor {RootTag : Type} {m₀ n₀ k₀ : ℕ}
    {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀} {P : RealPacketField RootTag F₀ n₀ b₀}
    {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
    (H : PreparedChain later source free Y B) (through : H.Through)
    (zero : ∀ᶠ a in atTop, ∀ i, (Y (idx i)).value (B.point a) = 0)
    (i : Fin q) (factor : Space ((n + q) + k) → ℝ)
    (reads : ∀ x ∈ (Y 0).core.realDomain, (Y 0).value x = factor x * (Y (idx i)).value x)
    (dimension : n ≤ n₀) : Nonempty (ExactZeroChart P A) := by
  refine H.exact_of_regular_room_zero step through zero (fun x hx => ?_) dimension
  have read := reads ((step.scalarMap 0).map x) ((step.scalarMap 0).admissible x hx)
  rw [(step.scalarMap 0).actual_pullback x hx, read, step.equation_at_input_zero x hx i, mul_zero]

end Square

#print axioms zero_data_of_vanishes_on_room
#print axioms JointGrowth.LaterWordsDraft.PreparedRegularStep.slot_value_zero
#print axioms PreparedChain.exact_of_regular_room_zero
#print axioms PreparedChain.exact_of_regular_factor

end Hilbert16.CleanRoom
