import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledActiveSquare
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
/-! # Conditioning at a retained equation after a physical change -/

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

variable {q : ℕ} (S : Rows V q) (X : ScheduledActiveRows E q)
  {D : ScheduledPreparedEndpoint source} (Q : V.Past D)
  {ρ σ : ℕ → ℝ} {N J M : ℕ} {s : ℕ → ℕ} {f : Space (D.n+D.k) → Space (E.n+E.k)}

/-- The new physical derivative is composed with the earlier
one at its exact arguments. Inverse losses add after converting
the earlier width to the new power scale.
Source: `05-elimination.tex:383–400,784–816`. -/
theorem continue_square
    (old : (R.square S X.vary X.unit X.frozen).Conditioned σ M)
    (step : ScheduledPhysicalStep D E f s ρ N) (price : ∀ᶠ a in atTop, ρ a ^ J ≤ σ (s a))
    (read : ∀ᶠ a in atTop, Q.mark.input =ᶠ[𝓝 (D.anchors.point a)] R.mark.input ∘ f) :
    ∃ Z : ScheduledActiveRows D q, (Q.square S Z.vary Z.unit Z.frozen).Conditioned ρ (N+J*M) := by
  obtain ⟨Z⟩ := X.transfer step.size
  obtain ⟨K, hK, left⟩ := step.cost
  obtain ⟨L, hL, right⟩ := old
  refine ⟨Z, K*L, mul_pos hK hL, ?_⟩
  filter_upwards [step.smooth, left, step.strict.tendsto_atTop.eventually right, price, read]
    with a hf u v gap eq
  have compare : Q.observe S =ᶠ[𝓝 (D.anchors.point a)] R.observe S ∘ f :=
    eq.mono fun _ h => congrArg (coordinateSelector (𝕜 := ℝ) S.pick) h
  have smooth : DifferentiableAt ℝ (R.observe S) (f (D.anchors.point a)) := by
    rw [step.point]
    exact R.observe_smooth _ _
  rw [Q.square_jacobian, compare.fderiv_eq, fderiv_comp _ smooth hf, step.point]
  rw [R.square_jacobian] at v
  have pos := u.1
  have bound : ‖(fderiv ℝ (R.observe S) (E.anchors.point (s a)) ∘L X.vary).inverse‖ ≤
      L * ((ρ a ^ J)^M)⁻¹ :=
    v.2.2.trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos (pow_pos pos _) _) (pow_le_pow_left₀ (pow_pos pos _).le gap _)) hL.le)
  rw [pow_add, pow_mul, mul_inv, mul_mul_mul_comm K L]
  exact ⟨pos, X.square Z (by positivity) v.2.1 bound u.2⟩

#print axioms continue_square

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
