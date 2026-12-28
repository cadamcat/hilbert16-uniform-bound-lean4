import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassivePair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixForward
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Differentiating earlier independent records after the two insertions -/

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


namespace Mark

variable {D W : ScheduledPreparedEndpoint source} (M : Mark V E)

namespace Pair

open ContinuousLinearMap

variable {M} {f : Space (D.n+D.k) → Space (E.n+E.k)}
  {u w : Space (D.n+D.k) → ℝ} {a : Fin E.m ↪o Fin D.m}
  (P : M.Pair D f u w a)
  {φ : Space (W.n+W.k) → Space (D.n+D.k)}

private theorem estimate {m n : ℕ} (p : Fin m → Fin n) (inj : Function.Injective p)
    (η : Fin m) (x : Space n) {C ε : ℝ} (one : 1 ≤ C) (pos : 0 ≤ ε)
    (kept : ‖coordinateSelector p x - Pi.single η 1‖ ≤ C * ε)
    (added : ∀ i, i ∉ range p → ‖x i‖ ≤ ε) :
    ‖x - Pi.single (p η) 1‖ ≤ C * ε := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans one) pos)).mpr fun i => ?_
  by_cases h : i ∈ range p
  · obtain ⟨j, rfl⟩ := h
    have le := (norm_le_pi_norm (coordinateSelector p x - Pi.single η 1) j).trans kept
    simpa only [Pi.sub_apply, coordinateSelector_apply, Pi.single_apply, inj.eq_iff] using le
  rw [Pi.sub_apply, Pi.single_eq_of_ne (show i ≠ p η from fun e => h ⟨η, e.symm⟩), sub_zero]
  exact (added i h).trans (le_mul_of_one_le_left pos one)

set_option maxHeartbeats 1300000 in
/-- Derivative loss in the earlier records is a fixed constant
once the three input variations are bounded. The last two
variations correspond to the newly introduced ordinary arguments.
Source: `05-elimination.tex:636–673,936–968`. -/
theorem column {ξ : Fin (E.n+E.k)} {η : Fin (M.position.before.n+M.position.before.k)}
    (held : ScheduledPassivePair E M.position ξ η)
    (old : E.NoCut) (move : Tendsto φ W.sourceFilter D.sourceFilter)
    (prior : Tendsto (f ∘ φ) W.sourceFilter E.sourceFilter)
    (continuous : ∀ᶠ x in W.sourceFilter, ContinuousAt φ x)
    (fullInput : ∀ᶠ x in W.sourceFilter, DifferentiableAt ℝ (P.prior.position.input ∘ φ) x)
    (smooth : ∀ᶠ x in W.sourceFilter, DifferentiableAt ℝ (f ∘ φ) x) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x in W.sourceFilter, ∀ v, ∀ ε : ℝ, 0 ≤ ε →
      ‖fderiv ℝ (f ∘ φ) x v - Pi.single ξ 1‖ ≤ ε →
      ‖fderiv ℝ (u ∘ φ) x v‖ ≤ ε →
      ‖fderiv ℝ (w ∘ φ) x v‖ ≤ ε →
      ‖fderiv ℝ (P.prior.position.input ∘ φ) x v - Pi.single (P.g.position η) 1‖ ≤ B * ε := by
  obtain ⟨K, pos, on⟩ := old.common_forward 1
  let B := max 1 K
  have one : 1 ≤ B := le_max_left _ _
  refine ⟨B, one, ?_⟩
  filter_upwards [move.eventually P.read, move.eventually P.extra, prior.eventually held,
    prior.eventually on, continuous, fullInput, smooth] with x read added fixed good cont full diff v ε hε close low high
  let F := P.prior.position.input ∘ φ
  have kept := good.2 _ M.member
  have h : ‖fderiv ℝ M.position.input ((f ∘ φ) x)‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one]
    exact (kept.2.2 1 le_rfl le_rfl).trans (le_max_right _ _)
  have fder : DifferentiableAt ℝ F x := by
    exact full
  refine estimate P.g.position P.g.position_injective η _ one hε ?_ ?_
  · have eq : P.g.project ∘ F =ᶠ[𝓝 x] M.position.input ∘ (f ∘ φ) := cont.eventually read
    rw [P.g.project_eq] at eq
    have same := eq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (ContinuousLinearMap.differentiableAt _) fder, ContinuousLinearMap.fderiv,
      fderiv_comp _ kept.2.1.differentiableAt diff] at same
    have result := congrArg (fun L : Space (W.n+W.k) →L[ℝ] Space (M.position.before.n+M.position.before.k) =>
      L v) same
    change ‖coordinateSelector P.g.position (fderiv ℝ F x v) - Pi.single η 1‖ ≤ _
    simp only [comp_apply] at result
    rw [result, ← fixed.2, ← map_sub]
    exact ((fderiv ℝ M.position.input _).le_of_opNorm_le h _).trans
      (mul_le_mul_of_nonneg_left close (zero_le_one.trans one))
  · intro j fresh
    let L : Space (P.prior.position.before.n+P.prior.position.before.k) →L[ℝ] ℝ := .proj j
    have observe : fderiv ℝ (L ∘ F) x v = fderiv ℝ F x v j := by
      rw [fderiv_comp _ L.differentiableAt fder, L.fderiv]
      rfl
    change ‖fderiv ℝ F x v j‖ ≤ ε
    rw [← observe]
    rcases added j fresh with first | second
    · have eq : L ∘ F =ᶠ[𝓝 x] u ∘ φ := cont.eventually first
      rw [eq.fderiv_eq]
      exact low
    · have eq : L ∘ F =ᶠ[𝓝 x] w ∘ φ := cont.eventually second
      rw [eq.fderiv_eq]
      exact high

end Pair

end Mark

#print axioms Mark.Pair.column

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
