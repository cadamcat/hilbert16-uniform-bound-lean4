import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExtensionCost
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainSteps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainTaylor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The stores before solving the center equation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} (C : ScheduledEvenCenter H i p l)


open private PacketFormula.monomials_pow PacketFormula.monomials_iterate from
  Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainTaylor

private theorem center_powers (i : Fin (d+1)) (z : Fin (n+1)) (p l j : ℕ) :
    ((PacketFormula.base i : PacketFormula (d+1) (n+1) m k).centerSum z p l j).Monomials = ∅ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [centerSum, Monomials, ih, empty_union]
    apply subset_empty_iff.mp
    refine (PacketFormula.monomials_pow _ _).trans ?_
    rw [PacketFormula.monomials_iterate, Monomials]

/-- These stores precede the center solve. They are read on the
independent coordinates and introduce no monomial divisors.
Source: `05-elimination.tex:264–281,731–748`. -/
theorem before_extension {β : Space m} :
    ScheduledExtension H.endpoint C.center.ambient.endpoint id β := by
  let Z := H.absorb _ (center_sum_wellFormed i (Fin.last n) p l (p-1)) C.sum C.positive
  have one : ScheduledExtension H.endpoint Z.endpoint id β := by
    refine ScheduledExtension.plain (PlainExtension.store H _
      (center_sum_wellFormed i (Fin.last n) p l (p-1)) C.sum C.positive ?_)
    intro γ mem
    rw [center_powers] at mem
    exact (notMem_empty _ mem).elim
  have two : ScheduledExtension Z.endpoint C.center.ambient.endpoint id β := by
    refine ScheduledExtension.plain (PlainExtension.store Z _
      (derivative_power_wellFormed i.castSucc (Fin.last n) (p-1)) C.center.read C.center.positive ?_)
    intro γ mem
    rw [PacketFormula.monomials_iterate, Monomials] at mem
    exact (notMem_empty _ mem).elim
  exact one.trans two

theorem before_scale (x : Space (n+1+k)) (hx : x ∈ C.center.ambient.endpoint.field.core.realDomain)
    (j : Fin m) : C.center.ambient.endpoint.field.scale x j = (Y 0).scale x j :=
  (C.center.read.storedMap.current_scale x hx j).trans
    (C.sum.storedMap.current_scale x (C.center.read.storedMap.admissible x hx) j)

#print axioms before_extension
#print axioms before_scale

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter
