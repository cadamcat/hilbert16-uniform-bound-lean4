import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # The physical square observed through an earlier center equation -/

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


open ContinuousLinearMap

/-- All the initial physical arguments of the center other than
the eliminated last variable and the frozen free entries.
Source: `05-elimination.tex:233–245,333–345,750–767`. -/
structure Rows (V : C.VisibleCall) (q : ℕ) where
  pick : Fin q → Fin (n+1+k)
  old : ∀ a i, pick a = Fin.castAdd k i → i.val + 1 < n+1
  ordinary : ∀ i : Fin (n+1), i.val + 1 < n+1 → ∃ j, pick j = Fin.castAdd k i
  extra : ∀ i : Fin k, i ∉ range free → ∃ j, pick j = Fin.natAdd (n+1) i

variable {q : ℕ} (S : Rows V q)

def observe : Space (E.n+E.k) → Space q := coordinateSelector S.pick ∘ R.mark.input

def square (J : Space q →L[ℝ] Space (E.n+E.k)) (unit : ‖J‖ ≤ 1)
    (fixed : ∀ v i, J v (Fin.natAdd E.n (E.oldFree i)) = 0) : Lower E R.position q where
  rows := R.paired.position ∘ S.pick
  old := by
    intro a i eq
    have le : C.center.ambient.endpoint.n ≤ R.position.before.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding R.paired.ordinary
    change n+1 ≤ R.position.before.n at le
    change R.paired.position (S.pick a) = _ at eq
    generalize h : S.pick a = j at eq
    induction j using Fin.addCases with
    | left j =>
      have lt := S.old a j h
      erw [ScheduledPreparedRetention.position, Fin.addCases_left] at eq
      have shift := R.passive.1 j
      change (R.paired.ordinary j).val = R.position.before.n - (n+1) + j.val at shift
      have val := congrArg Fin.val (Fin.castAdd_inj.mp eq)
      omega
    | right j =>
      erw [ScheduledPreparedRetention.position, Fin.addCases_right] at eq
      have val := congrArg Fin.val eq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at val
      omega
  vary := J
  unit := unit
  frozen := fixed

variable (J : Space q →L[ℝ] Space (E.n+E.k)) (unit : ‖J‖ ≤ 1)
    (fixed : ∀ v i, J v (Fin.natAdd E.n (E.oldFree i)) = 0)

theorem covers_square : Covers (R := R) (R.square S J unit fixed) := by
  constructor
  · intro j lt
    obtain ⟨a, ha⟩ := S.ordinary j lt
    refine ⟨a, ?_⟩
    change R.paired.position (S.pick a) = _
    rw [ha]
    erw [ScheduledPreparedRetention.position, Fin.addCases_left]
  · intro j ne
    obtain ⟨a, ha⟩ := S.extra j ne
    refine ⟨a, ?_⟩
    change R.paired.position (S.pick a) = _
    rw [ha]
    erw [ScheduledPreparedRetention.position, Fin.addCases_right]

theorem observe_formula :
    R.observe S = coordinateSelector (𝕜 := ℝ) (R.paired.position ∘ S.pick) ∘ R.position.input := by
  unfold observe Mark.input mark
  dsimp only
  rw [R.paired.project_eq]
  rfl

theorem observe_smooth (a : ℕ) : DifferentiableAt ℝ (R.observe S) (E.anchors.point a) := by
  rw [R.observe_formula]
  exact (ContinuousLinearMap.differentiableAt _).comp _
    (E.position_analytic R.member _ (E.anchors.admissible a)).differentiableAt

theorem square_jacobian (a : ℕ) :
    (R.square S J unit fixed).jacobian a = fderiv ℝ (R.observe S) (E.anchors.point a) ∘L J := by
  rw [R.observe_formula, fderiv_comp _ (ContinuousLinearMap.differentiableAt _)
    (E.position_analytic R.member _ (E.anchors.admissible a)).differentiableAt, ContinuousLinearMap.fderiv]
  rfl

#print axioms square
#print axioms covers_square
#print axioms observe_formula
#print axioms observe_smooth
#print axioms square_jacobian

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
