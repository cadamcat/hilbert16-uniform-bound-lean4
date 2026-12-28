import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixMotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayIdentify
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseDifferential
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Reading physical rows of the completed derivative -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable {q d : ℕ}

namespace Coordinates

variable {R} (C : R.Coordinates q d)

variable {U : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention U p.before)

open private ScheduledPreparedEndpoint.embed_value from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixMotion

theorem frozen_indices (R : ScheduledComparedLift E D p X ν r s order target) (member : p ∈ E.path) (i : Fin k) :
    R.complete.oldFree (X.free (p.before.oldFree i)) ∈ range R.result.oldFree := by
  obtain ⟨count, _⟩ := scheduled_suffix_free member
  obtain ⟨_, _, _, _, start, _⟩ := E.chain.suffix_map p member
  have eq := p.before.chain.initial_signature
  rw [start] at eq
  have names : HEq E.oldFree p.before.oldFree := E.chain.initial_signature.2.2.2.symm.trans eq.2.2.2
  rw [← R.matched count _ _ (ScheduledPreparedEndpoint.embed_value count names i)]
  exact R.pair.frozen_indices _

def tangent (R : ScheduledComparedLift E D p X ν r s order target) (x : Space (R.result.n+R.result.k)) :=
  fderiv ℝ X.input (R.complete.map x) ∘L fderiv ℝ R.complete.map x

theorem tangent_eq :
    ∀ᶠ x in R.result.sourceFilter,
      DifferentiableAt ℝ R.physical x ∧ fderiv ℝ R.physical x = tangent R x := by
  filter_upwards [R.pair.uncut.source_inside, (R.sends.tendsto_source R.strict).eventually X.smooth]
    with x hx h
  have smooth := (R.complete.analytic x hx).differentiableAt
  exact ⟨h.differentiableAt.comp x smooth, fderiv_comp _ h.differentiableAt smooth⟩

theorem tangent_frozen (member : p ∈ E.path) (fixed : C.Frozen) :
    ∀ᶠ x in R.result.sourceFilter, ∀ v, ScheduledFrozen p.before
      (tangent R x (C.includeInputs v)) := by
  have old := E.chain.earlier_uncut R.pair.center p member
  filter_upwards [R.pair.uncut.source_inside, (R.sends.tendsto_source R.strict).eventually
    (X.differential old)] with x hx read v i
  have free := (read (fderiv ℝ R.complete.map x (C.includeInputs v))).2.2 (p.before.oldFree i)
  let j := X.free (p.before.oldFree i)
  let L : Space (D.n+D.k) →L[ℝ] ℝ := .proj (Fin.natAdd D.n j)
  let M : Space (R.result.n+R.result.k) →L[ℝ] ℝ := .proj (Fin.natAdd R.result.n (R.complete.oldFree j))
  have eq : L ∘ R.complete.map =ᶠ[𝓝 x] M :=
    Eventually.mono (R.result.field.core.realDomain_open.mem_nhds hx) fun y hy => R.complete.free_input y hy j
  have diff := (L.hasFDerivAt.comp x (R.complete.analytic x hx).differentiableAt.hasFDerivAt).fderiv.symm.trans
    (eq.fderiv_eq.trans M.hasFDerivAt.fderiv)
  refine free.trans ((congrArg (fun A : Space (R.result.n+R.result.k) →L[ℝ] ℝ =>
    A (C.includeInputs v)) diff).trans ?_)
  obtain ⟨a, ha⟩ := frozen_indices (R := R) member i
  change C.includeInputs v (Fin.natAdd R.result.n (R.complete.oldFree (X.free (p.before.oldFree i)))) = 0
  rw [← ha]
  exact fixed v a

theorem tangent_rows (member : p ∈ E.path) :
    ∀ᶠ x in R.result.sourceFilter, ∀ v,
      (∀ j, tangent R x (C.includeInputs v) (C.lower j) = (C.jacobian x v).1 j) ∧
      fderiv ℝ (p.before.slots w).value (R.physical x)
        (tangent R x (C.includeInputs v)) = (C.jacobian x v).2 := by
  have old := E.chain.earlier_uncut R.pair.center p member
  filter_upwards [R.pair.uncut.source_inside, (R.sends.tendsto_source R.strict).eventually
    (X.differential old)] with x hx read v
  let d := fderiv ℝ R.complete.map x (C.includeInputs v)
  obtain ⟨last, ord, free⟩ := read d
  constructor
  · intro j
    change fderiv ℝ X.input (R.complete.map x) d (C.lower j) = d (row X (C.lower j))
    have retained := C.old j
    generalize C.lower j = i at retained ⊢
    induction i using Fin.addCases with
    | left i =>
      rw [row, selectIndex, Fin.addCases_left]
      exact ord i _ (retained i rfl) rfl
    | right i =>
      rw [row, selectIndex, Fin.addCases_right]
      exact free i
  · let axis : Space (D.n+D.k) →L[ℝ] ℝ := .proj (Fin.castAdd D.k X.axis)
    have diff := (axis.hasFDerivAt.comp x (R.complete.analytic x hx).differentiableAt.hasFDerivAt).fderiv
    exact last.trans (congrArg (fun A : Space (R.result.n+R.result.k) →L[ℝ] ℝ =>
      A (C.includeInputs v)) diff.symm)

#print axioms frozen_indices
#print axioms tangent_eq
#print axioms tangent_frozen
#print axioms tangent_rows

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
