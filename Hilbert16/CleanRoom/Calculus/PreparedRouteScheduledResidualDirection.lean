import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
/-! # The single independent direction of a relative promotion -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPromotionReplay

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  (R : ScheduledPromotionReplay E O w)

/-- The direction is chosen before asking for any derivative bounds.
Source: `05-elimination.tex:103–155`. -/
structure Replacement (ξ : Fin (R.result.n + R.result.k)) : Prop where
  fresh : ξ ∉ range R.paired.position
  only : ∀ i, i ∉ range R.paired.position → i = ξ

theorem replacement : ∃ ξ, R.Replacement ξ := by
  classical
  have kept : Fintype.card {i // i ∈ range R.paired.position} = E.n + E.k := by
    change Fintype.card (range R.paired.position) = _
    rw [Set.card_range_of_injective R.paired.position_injective, Fintype.card_fin]
  have one : Fintype.card {i // i ∉ range R.paired.position} = 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, kept, R.balance, Nat.add_sub_cancel_left]
  obtain ⟨j, unique⟩ := Fintype.card_eq_one_iff.mp one
  exact ⟨j.val, j.property, fun i fresh => congrArg Subtype.val (unique ⟨i, fresh⟩)⟩

variable {R} {ξ : Fin (R.result.n + R.result.k)}

theorem Replacement.ordinary (h : R.Replacement ξ) (j : Fin R.result.n)
    (fresh : j ∉ range R.paired.ordinary) : Fin.castAdd R.result.k j = ξ := by
  apply h.only
  rintro ⟨i, hi⟩
  induction i using Fin.addCases with
  | left i =>
    simp only [ScheduledPreparedRetention.position, Fin.addCases_left] at hi
    exact fresh ⟨i, Fin.castAdd_inj.mp hi⟩
  | right i =>
    simp only [ScheduledPreparedRetention.position, Fin.addCases_right, Fin.ext_iff,
      Fin.val_castAdd, Fin.val_natAdd] at hi
    omega

theorem Replacement.independent (h : R.Replacement ξ) (j : Fin R.extension.freeCount)
    (fresh : R.extension.signature.freeNode j ∉ range R.extension.oldNode) :
    Fin.natAdd R.result.n (R.freeIndex j) = ξ := by
  apply h.only
  rintro ⟨i, hi⟩
  induction i using Fin.addCases with
  | left i =>
    simp only [ScheduledPreparedRetention.position, Fin.addCases_left, Fin.ext_iff,
      Fin.val_castAdd, Fin.val_natAdd] at hi
    omega
  | right i =>
    simp only [ScheduledPreparedRetention.position, Fin.addCases_right] at hi
    have eq := Fin.natAdd_injective _ _ hi
    have same := R.freeIndex.injective ((R.freeIndex_old i).trans eq)
    exact fresh ⟨E.F.freeNode i, (R.eligible.1 i).trans (congrArg R.extension.signature.freeNode same)⟩

/-- Retained scales are constant in the new independent direction
on the entire common ordinary room. -/
theorem Replacement.retained (h : R.Replacement ξ) (uncut : E.NoCut) :
    ∀ᶠ x in R.result.sourceFilter, ∀ i ∈ range R.extension.oldNode,
      Target.scalePartial R.result.field.core x (Pi.single ξ 1) (R.scaleIndex i) = 0 := by
  obtain ⟨δ, pos, room⟩ := R.paired.component_room R.history.1 uncut (R.history.noCut uncut)
  refine R.result.source_eventually.mpr ⟨δ, pos, ?_⟩
  filter_upwards [room, R.paired.component_readings R.history.1] with a inside active x hx i kept
  obtain ⟨j, rfl⟩ := kept
  rw [R.scaleIndex_old, Target.scalePartial]
  apply R.paired.derivative_inserted (g := fun y => E.field.scale y j) _ ξ h.fresh
  filter_upwards [active x (inside hx)] with y hy
  exact (congrFun (RealPacketField.scale_eq_real _ _ hy.target) _).symm.trans (hy.scale j)

/-- Any fresh free node contributes the derivative of the unique
new absolute free input. -/
theorem Replacement.free_partial (h : R.Replacement ξ) (x : Space (R.result.n + R.result.k))
    (hx : x ∈ R.result.field.core.realDomain) (j : Fin R.extension.freeCount)
    (fresh : R.extension.signature.freeNode j ∉ range R.extension.oldNode) :
    Target.scalePartial R.result.field.core x (Pi.single ξ 1)
      (R.scaleIndex (R.extension.signature.freeNode j)) = 1 := by
  rw [R.scaleIndex_free, Target.independent_partial _ hx, h.independent j fresh, Pi.single_eq_same]

#print axioms replacement
#print axioms Replacement.ordinary
#print axioms Replacement.independent
#print axioms Replacement.retained
#print axioms Replacement.free_partial

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
