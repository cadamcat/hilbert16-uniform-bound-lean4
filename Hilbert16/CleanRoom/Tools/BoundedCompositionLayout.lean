import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedSquareComposition
import Hilbert16.CleanRoom.Tools.BoundedTerminalRoom
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The layout with the lower calculation's independent ordering -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open ContinuousLinearMap

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : Endpoint source} {i : Fin (X.d+1)} {p : ℕ} {mode : Mode}
  (B : BoundedPrefix X i p mode) {J I' D : Endpoint source}
  (S : Segment B.E J D) (V : Segment X I' D) {r : ℕ} (L : Layout S 0 r)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The lower layout supplies the final independent coordinate order.
The original free indices are carried through the original bounded
prefix's bijective free embedding. Every added input of the composed
start has its stored record reading. -/
theorem BoundedPrefix.composed_layout
    (clock : V.index = B.segment.index ∘ S.index)
    (free : ∀ j, V.oldFree j = S.oldFree (B.segment.oldFree j))
    (stored : V.earlier.StoresOrdinary) :
    ∃ (M : Layout V 0 V.retention.addedCount) (R : Space (X.n+0) →L[ℝ] Space (B.E.n+0)),
      R.IsInvertible ∧ ‖R.inverse‖ ≤ 1 ∧ M.records = V.retention.extra ∧
      ∀ t z, M.assemble t z = L.assemble t (R z) := by
  let σ : Fin (X.n+0) ≃ Fin (B.E.n+0) := finCongr (congrArg (·+0) B.dimension.symm)
  have injective : Function.Injective B.segment.oldFree :=
    (Fin.cast_injective B.segment.sameFree).comp B.segment.retention.free.injective
  let τ := Equiv.ofBijective B.segment.oldFree ⟨injective,B.oldFree_surjective⟩
  let π := finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)
  have πOrd (j : Fin (X.n+0)) : π (Fin.castAdd X.k j) = Fin.castAdd B.E.k (σ j) := by simp [π]
  have πFree (j : Fin X.k) : π (Fin.natAdd (X.n+0) j) = Fin.natAdd (B.E.n+0) (B.segment.oldFree j) := by simp [π,τ]
  let R := coordinateSelector (𝕜 := ℝ) σ.symm
  let Q := coordinateSelector (𝕜 := ℝ) σ
  have right : R ∘L Q = .id ℝ (Space (B.E.n+0)) := by
    apply ContinuousLinearMap.ext
    intro x
    funext j
    exact congrArg x (σ.apply_symm_apply j)
  have left : Q ∘L R = .id ℝ (Space (X.n+0)) := by
    apply ContinuousLinearMap.ext
    intro x
    funext j
    exact congrArg x (σ.symm_apply_apply j)
  have inverse : R.inverse = Q := inverse_eq right left
  have normQ : ‖Q‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro j
    exact norm_le_pi_norm x (σ j)
  let M : Layout V 0 V.retention.addedCount :=
    { perm := π.trans L.perm
      old := fun j => by rw [Equiv.trans_apply,πFree,L.old,free]
      records := V.retention.extra
      exogenous := ⟨Fin.elim0,fun j => Fin.elim0 j⟩
      added := by
        intro j
        constructor
        · rintro (member | ⟨x,_⟩)
          · exact (V.retention.mem_extra j).mp member
          · exact Fin.elim0 x
        · intro h
          exact Or.inl ((V.retention.mem_extra j).mpr h)
      disjoint := disjoint_left.mpr fun _ _ ⟨j,_⟩ => Fin.elim0 j
      passive := fun j => Fin.elim0 j
      free_records := fun i j eq x _ => by rw [eq]; exact V.read_added_free x j
      bounded_records := fun i j eq => by rw [eq]; exact V.boundedOutput_of_store j (stored j) }
  refine ⟨M,R,IsInvertible.of_inverse right left,inverse.symm ▸ normQ,rfl,?_⟩
  intro t z
  funext j
  obtain ⟨j,rfl⟩ := M.perm.surjective j
  induction j using Fin.addCases with
  | left j =>
    have eq : M.perm (Fin.castAdd X.k j) = L.perm (Fin.castAdd B.E.k (σ j)) := by
      change L.perm (π (Fin.castAdd X.k j)) = _
      rw [πOrd]
    calc
      M.assemble t z (M.perm (Fin.castAdd X.k j)) = z j := by simp [Layout.assemble]
      _ = L.assemble t (R z) (M.perm (Fin.castAdd X.k j)) := by
        rw [eq,Layout.assemble,Equiv.symm_apply_apply,Fin.append_left]
        exact congrArg z (σ.symm_apply_apply j).symm
  | right j =>
    have eq : M.perm (Fin.natAdd (X.n+0) j) = L.perm (Fin.natAdd (B.E.n+0) (B.segment.oldFree j)) := by
      change L.perm (π (Fin.natAdd (X.n+0) j)) = _
      rw [πFree]
    rw [show M.assemble t z (M.perm (Fin.natAdd (X.n+0) j)) =
      X.field.freeInput (X.anchors.point (V.index t)) j by simp [Layout.assemble]]
    rw [eq,Layout.assemble,Equiv.symm_apply_apply,Fin.append_right,clock,Function.comp_apply,
      ← B.regular.1.exact_hit (S.index t)]
    exact B.regular.1.explicit _ (B.E.anchors.admissible _) j

#print axioms BoundedPrefix.composed_layout

end Hilbert16.CleanRoom.InductionCases
