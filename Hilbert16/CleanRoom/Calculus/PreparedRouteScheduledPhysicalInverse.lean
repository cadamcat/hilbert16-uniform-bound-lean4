import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseDifferential
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # An inverse estimate on all physical directions -/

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

def ScheduledFrozen (E : ScheduledPreparedEndpoint source) (v : Space (E.n+E.k)) :=
  ∀ i, v (Fin.natAdd E.n (E.oldFree i)) = 0

/-- An inverse estimate independent of the enumeration of the
active coordinates. Source: `05-elimination.tex:84–98,184–218,354–400`. -/
def ScheduledRecovers (D E : ScheduledPreparedEndpoint source)
    (L : Space (D.n+D.k) →L[ℝ] Space (E.n+E.k)) (K : ℝ) :=
  ∀ v, ScheduledFrozen E v → ∃ d, ScheduledFrozen D d ∧ L d = v ∧ ‖d‖ ≤ K * ‖v‖

theorem ScheduledRecovers.comp {U : ScheduledPreparedEndpoint source}
    {L : Space (D.n+D.k) →L[ℝ] Space (E.n+E.k)}
    {J : Space (E.n+E.k) →L[ℝ] Space (U.n+U.k)}
    {K M : ℝ} (after : ScheduledRecovers E U J M) (before : ScheduledRecovers D E L K)
    (pos : 0 ≤ K) : ScheduledRecovers D U (J ∘L L) (K*M) := by
  intro v hv
  obtain ⟨x, fixed, hit, le⟩ := after v hv
  obtain ⟨d, frozen, read, bound⟩ := before x fixed
  refine ⟨d, frozen, (congrArg J read).trans hit, ?_⟩
  rw [mul_assoc]
  exact bound.trans (mul_le_mul_of_nonneg_left le pos)

open private ScheduledTransverseInput.fixed_last from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseDifferential

/-- An invertible observed square supplies all original physical
directions. Its last row is the derivative of a regular transverse
coordinate, and the remaining rows cover the other active inputs.
Source: `05-elimination.tex:233–245,333–345,354–400`. -/
theorem scheduled_physical_inverse {q N : ℕ} (position : Fin (E.n+E.k) → Fin N)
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
    (large : 1 ≤ M) (forward : ‖W‖ ≤ M) :
    ScheduledRecovers D E L (K*M) := by
  classical
  intro v hv
  let y : Space q := fun j => if h : lower j ∈ range position then v h.choose else 0
  have matchRow (i j) (eq : lower j = position i) : y j = v i := by
    have h : lower j ∈ range position := ⟨i, eq.symm⟩
    exact (dif_pos h).trans (congrArg v (inj (h.choose_spec.trans eq)))
  let x := A.inverse (y, W v)
  have applied : A x = (y, W v) := regular.self_apply_inverse _
  refine ⟨U x, fixed x, ?_, ?_⟩
  · have same (i) (covered : ∃ j, lower j = position i) : L (U x) i = v i := by
      obtain ⟨j, h⟩ := covered
      rw [read x i j h, applied]
      exact matchRow i j h
    refine ScheduledTransverseInput.fixed_last W z last slope _ _ ?_ (fun _ lt => same _ (cover _ lt)) ?_
    · rw [lastRow, applied]
    · intro i
      by_cases orig : i ∈ range E.oldFree
      · obtain ⟨a, rfl⟩ := orig
        exact (moves x a).trans (hv a).symm
      exact same _ (extra i orig)
  · have cap : ‖y‖ ≤ ‖v‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => ?_
      dsimp only [y]
      split
      · exact norm_le_pi_norm _ _
      · rw [norm_zero]
        exact norm_nonneg _
    have estimate : ‖(y, W v)‖ ≤ M * ‖v‖ := by
      rw [Prod.norm_def]
      exact max_le (cap.trans (le_mul_of_one_le_left (norm_nonneg _) large)) (W.le_of_opNorm_le forward _)
    rw [mul_assoc]
    exact ((U.le_of_opNorm_le unit x).trans_eq (one_mul _)).trans
      ((A.inverse.le_of_opNorm_le bound _).trans (mul_le_mul_of_nonneg_left estimate
        ((norm_nonneg _).trans bound)))

#print axioms ScheduledRecovers.comp
#print axioms scheduled_physical_inverse

end Hilbert16.CleanRoom.Route
