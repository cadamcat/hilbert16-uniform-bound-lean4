import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Choosing a full square of the active variables -/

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

namespace ScheduledActiveRows

variable {q : ℕ} (X : ScheduledActiveRows E q)

theorem restore {v : Space (E.n+E.k)} (frozen : ScheduledFrozen E v) :
    X.vary (v ∘ X.rows) = v := by
  funext i
  by_cases used : i ∈ range X.rows
  · obtain ⟨j, rfl⟩ := used
    exact X.read _ _
  rw [X.off _ _ used]
  induction i using Fin.addCases with
  | left i => exact (used (X.ordinary i)).elim
  | right i =>
    have fixed : i ∈ range E.oldFree := Classical.byContradiction fun h => used (X.extra i h)
    obtain ⟨j, rfl⟩ := fixed
    exact (frozen j).symm

include X in
theorem cardinal : q + k = E.n + E.k := by
  let f := Sum.elim (⇑X.rows) (fun i => Fin.natAdd E.n (E.oldFree i))
  have bij : Function.Bijective f := by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (X.rows.injective h)
      · exact (X.fixed b ⟨a, h⟩).elim
      · exact (X.fixed a ⟨b, h.symm⟩).elim
      · exact congrArg Sum.inr (E.oldFree.injective (Fin.natAdd_injective _ _ h))
    · intro i
      induction i using Fin.addCases with
      | left i =>
        obtain ⟨j, h⟩ := X.ordinary i
        exact ⟨Sum.inl j, h⟩
      | right i =>
        by_cases fixed : i ∈ range E.oldFree
        · obtain ⟨j, rfl⟩ := fixed
          exact ⟨Sum.inr j, rfl⟩
        obtain ⟨j, h⟩ := X.extra i fixed
        exact ⟨Sum.inl j, h⟩
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (Equiv.ofBijective f bij)

include X in
theorem transfer (size : D.n + D.k = E.n + E.k) : Nonempty (ScheduledActiveRows D q) := by
  obtain ⟨r, ⟨Y⟩⟩ := exists_rows D
  have eq : r = q := Nat.add_right_cancel (Y.cardinal.trans (size.trans X.cardinal.symm))
  subst r
  exact ⟨Y⟩

private theorem bounded_inverse {L : Space q →L[ℝ] Space q} {K : ℝ} (pos : 0 ≤ K)
    (bound : ∀ v, ∃ d, L d = v ∧ ‖d‖ ≤ K * ‖v‖) :
    L.IsInvertible ∧ ‖L.inverse‖ ≤ K := by
  have onto : Function.Surjective L.toLinearMap := fun v => (bound v).imp fun _ h => h.1
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr onto, onto⟩).toContinuousLinearEquiv
  have good : L.IsInvertible := ⟨e, rfl⟩
  refine ⟨good, opNorm_le_bound _ pos fun v => ?_⟩
  obtain ⟨x, rfl, h⟩ := bound v
  rwa [good.inverse_apply_self]

/-- At the next hit any enumeration of all unfrozen inputs may be
used. Surjectivity with a power bound is enough because the number
of active directions is unchanged. Source: `05-elimination.tex:319–345,784–816`. -/
theorem square (Z : ScheduledActiveRows D q)
    {A : Space (E.n+E.k) →L[ℝ] Space q} {L : Space (D.n+D.k) →L[ℝ] Space (E.n+E.k)}
    {K M : ℝ} (pos : 0 ≤ K) (regular : (A ∘L X.vary).IsInvertible)
    (bound : ‖(A ∘L X.vary).inverse‖ ≤ M) (through : ScheduledRecovers D E L K) :
    ((A ∘L L) ∘L Z.vary).IsInvertible ∧ ‖((A ∘L L) ∘L Z.vary).inverse‖ ≤ K*M := by
  apply bounded_inverse (mul_nonneg pos ((norm_nonneg _).trans bound))
  intro v
  let w := (A ∘L X.vary).inverse v
  obtain ⟨d, held, hit, cap⟩ := through (X.vary w) (X.frozen w)
  refine ⟨d ∘ Z.rows, ?_, ?_⟩
  · rw [comp_apply, comp_apply, Z.restore held, hit]
    exact regular.self_apply_inverse _
  · have le : ‖d ∘ Z.rows‖ ≤ ‖d‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr fun j => norm_le_pi_norm d (Z.rows j)
    rw [mul_assoc]
    exact (le.trans cap).trans (mul_le_mul_of_nonneg_left
      (((X.vary.le_of_opNorm_le X.unit _).trans_eq (one_mul _)).trans
        ((A ∘L X.vary).inverse.le_of_opNorm_le bound _)) pos)

end ScheduledActiveRows

#print axioms ScheduledActiveRows.restore
#print axioms ScheduledActiveRows.cardinal
#print axioms ScheduledActiveRows.transfer
#print axioms ScheduledActiveRows.square

end Hilbert16.CleanRoom.Route
