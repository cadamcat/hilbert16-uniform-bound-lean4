import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterFloorChoice
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterVisibility
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterInterval
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteVisibleCenterScales
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Threshold
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse and inherited floors at the numerical center -/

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


/-- The measured transverse value selects the numerical floor.
Select the center regime on the same clock, before the next
flag extension or any realization of the floor.
Source: `05-elimination.tex:593–605,731–759,836–852,870–876`. -/
theorem numerical_call (δ : NumericalWidth)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ (p-1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0) :
    ∃ V : C.VisibleCall,
      ((V.TransverseFloor ∧ Visible (alongFloor δ V.line.clock V.line.strict) V.line.transverse) ∨
       (V.width.value = δ.value ∘ V.line.clock ∧ FloorNegligible V.width V.line.transverse)) ∧
      (Visible V.width (scheduledSamples V.lower V.slot) ∨
        FloorNegligible V.width (scheduledSamples V.lower V.slot)) := by
  obtain ⟨N, line, clock, center⟩ := C.physical_line an coeff top
  have limit := selected_directional_jet_tendsto_frozen (B := B) (H.rawReady.1.complex i)
    (H.rawReady.2.2.1 i) (fun _ _ => rfl) (H.solverReady.2.1 i) an coeff (Fin.last n) (p-1)
    B.point id strictMono_id B.ordinary_converges (fun _ => rfl)
  rw [lower] at limit
  have small : Tendsto line.transverse atTop (𝓝 0) := limit.comp line.strict.tendsto_atTop
  obtain ⟨s, hs, θ, transverse⟩ := prepared_center_floor_choice
    (alongFloor δ line.clock line.strict) line.transverse small
  let shift (a : ℕ) := a + N
  have grows : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
  obtain ⟨t, ht, cases⟩ := prepared_selected_center_floor_modes θ (C.samples ∘ shift ∘ s)
  let V : C.VisibleCall :=
    ⟨shift ∘ s ∘ t, grows.comp (hs.comp ht), alongFloor θ t ht, line.reindex (s ∘ t) (hs.comp ht),
      congrArg (fun f => f ∘ s ∘ t) clock, congrArg (fun f => f ∘ s ∘ t) center⟩
  refine ⟨V, ?_, ?_⟩
  · rcases transverse with ⟨direct, K, hK, bound⟩ | ⟨inherited, negligible⟩
    · exact Or.inl ⟨fun a => direct (t a), K, hK, ht.tendsto_atTop.eventually bound⟩
    · refine Or.inr ⟨congrArg (· ∘ t) inherited, fun K => ?_⟩
      filter_upwards [ht.tendsto_atTop.eventually (negligible K)] with a h
      rw [Real.norm_eq_abs]
      exact h
  · rcases cases with visible | negligible
    · exact Or.inl visible
    · refine Or.inr fun K => ?_
      filter_upwards [negligible K] with a h
      rw [Real.norm_eq_abs]
      exact h

#print axioms numerical_call

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter
