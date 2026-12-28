import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # An inverse on the slice fixing a specified parameter -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open ContinuousLinearMap

def ScheduledRecoversAt (D E : ScheduledPreparedEndpoint source)
    (ξ : Fin (D.n+D.k)) (L : Space (D.n+D.k) →L[ℝ] Space (E.n+E.k)) (K : ℝ) :=
  ∀ v, ScheduledFrozen E v → ∃ d, ScheduledFrozen D d ∧ d ξ = 0 ∧ L d = v ∧ ‖d‖ ≤ K * ‖v‖

private def heldProjection {N : ℕ} (ξ : Fin N) : Space N →L[ℝ] Space N :=
  ContinuousLinearMap.pi fun i => if i = ξ then 0 else ContinuousLinearMap.proj i

private theorem held_apply {N : ℕ} (ξ : Fin N) (v : Space N) (i : Fin N) :
    heldProjection ξ v i = if i = ξ then 0 else v i := by
  by_cases eq : i = ξ <;> simp [heldProjection, eq]

/-- Keep the exogenous input fixed in the right inverse. The
chosen square already acts in this smaller slice, so there is
no additional norm loss.
Source: `05-elimination.tex:233–245,333–345,354–400`. -/
theorem scheduled_held_inverse {q N : ℕ} (position : Fin (E.n+E.k) → Fin N)
    (inj : Function.Injective position) (lower : Fin q → Fin N)
    (cover : ∀ i : Fin E.n, i.val+1 < E.n → ∃ j, lower j = position (Fin.castAdd E.k i))
    (extra : ∀ i : Fin E.k, i ∉ range E.oldFree → ∃ j, lower j = position (Fin.natAdd E.n i))
    (L : Space (D.n+D.k) →L[ℝ] Space (E.n+E.k)) (U : Space q × ℝ →L[ℝ] Space (D.n+D.k))
    (unit : ‖U‖ ≤ 1) (fixed : ∀ x, ScheduledFrozen D (U x))
    (moves : ∀ x, ScheduledFrozen E (L (U x)))
    (A : Space q × ℝ →L[ℝ] Space q × ℝ) (W : Space (E.n+E.k) →L[ℝ] ℝ)
    (read : ∀ x i j, lower j = position i → L (U x) i = (A x).1 j)
    (lastRow : ∀ x, W (L (U x)) = (A x).2)
    (z : Fin E.n) (last : z.val+1 = E.n) (slope : W (Pi.single (Fin.castAdd E.k z) 1) ≠ 0)
    {K M : ℝ} (regular : A.IsInvertible) (bound : ‖A.inverse‖ ≤ K)
    (large : 1 ≤ M) (forward : ‖W‖ ≤ M)
    {ξ : Fin (D.n+D.k)} (keep : ∀ x, U x ξ = 0) :
    ScheduledRecoversAt D E ξ L (K*M) := by
  let P := heldProjection ξ
  have preserve (x) : P (U x) = U x := by
    funext j
    rw [show P = heldProjection ξ from rfl, held_apply]
    split
    · subst j
      exact (keep x).symm
    · rfl
  have recover := scheduled_physical_inverse (D := D) (E := E)
    position inj lower cover extra (L ∘L P) U unit fixed
    (fun x => by rw [comp_apply, preserve]; exact moves x) A W
    (fun x => by rw [comp_apply, preserve]; exact read x)
    (fun x => by rw [comp_apply, preserve]; exact lastRow x)
    z last slope regular bound large forward
  intro v frozen
  obtain ⟨d, held, hit, cap⟩ := recover v frozen
  refine ⟨P d, ?_, ?_, hit, le_trans ?_ cap⟩
  · intro i
    change heldProjection ξ d _ = _
    rw [held_apply, held i, ite_self]
  · exact (held_apply ξ d ξ).trans (if_pos rfl)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr fun i => ?_
    change ‖heldProjection ξ d i‖ ≤ _
    rw [held_apply]
    split
    · rw [norm_zero]
      exact norm_nonneg _
    · exact norm_le_pi_norm d i


#print axioms scheduled_held_inverse

end Hilbert16.CleanRoom.Route
