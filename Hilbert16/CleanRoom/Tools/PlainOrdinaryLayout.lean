import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityLayout
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
/-! # The square layout of a plain ordinary-coordinate change

A plain chart with unchanged ordinary dimension has no added records
or exogenous coordinates. A differentiable local left inverse of its
ordinary-coordinate map gives the regular Jacobian at each exact hit.
Source: `05-elimination.tex:84–98,184–201,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W : Endpoint source}

/-- The independent ordinary coordinates of an unaugmented block,
with every old free coordinate kept in its original position. -/
def plainOrdinary (C : Segment X X W) (plain : C.Plain) (dim : X.n = W.n) : Layout C 0 0 where
  perm := finCongr (by
    change X.n + X.k = W.n + W.k
    rw [dim,C.sameFree])
  old j := by
    apply Fin.ext
    simp only [finCongr_apply,Fin.val_cast,Fin.val_natAdd,Nat.add_zero,plain.oldFree]
    rw [dim]
  records := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  exogenous := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  added j := by
    have mem : j ∈ range C.retention.position := by
      rw [plain.1]
      exact ⟨j,Retention.identity_position X j⟩
    constructor
    · rintro (⟨i,_⟩ | ⟨i,_⟩) <;> exact Fin.elim0 i
    · exact fun h => (h mem).elim
  disjoint := disjoint_left.mpr fun _ h _ => h.elim fun i _ => Fin.elim0 i
  passive i := Fin.elim0 i
  free_records i := Fin.elim0 i
  bounded_records i := Fin.elim0 i

set_option backward.isDefEq.respectTransparency false in
theorem plainOrdinary_assemble (C : Segment X X W) (plain : C.Plain) (dim : X.n = W.n)
    (hits : C.Hits) (a : ℕ) (z : Space X.n) :
    (plainOrdinary C plain dim).assemble a z =
      Fin.append (fun j => z (Fin.cast dim.symm j)) (W.field.freeInput (W.anchors.point a)) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have place : (plainOrdinary C plain dim).perm.symm (Fin.castAdd W.k j) =
      Fin.castAdd X.k (Fin.cast dim.symm j) := by
      apply Fin.ext
      rfl
    rw [Layout.assemble,place,Fin.append_left,Fin.append_left]
  · intro j
    have place : (plainOrdinary C plain dim).perm.symm (Fin.natAdd W.n j) =
      Fin.natAdd X.n (Fin.cast C.sameFree.symm j) := by
      apply Fin.ext
      change W.n + j.val = X.n + j.val
      rw [dim]
    erw [Layout.assemble,place,Fin.append_right,Fin.append_right]
    rw [← hits.exact_hit, hits.explicit _ (W.anchors.admissible a), plain.oldFree,Fin.cast_cast,Fin.cast_eq_self]

theorem plainOrdinary_square (C : Segment X X W) (plain : C.Plain) (dim : X.n = W.n)
    (hits : C.Hits) (a : ℕ) (z : Space X.n) :
    (plainOrdinary C plain dim).square a z =
      X.field.ordinaryInput (C.input (Fin.append (fun j => z (Fin.cast dim.symm j))
        (W.field.freeInput (W.anchors.point a)))) := by
  unfold Layout.square Layout.physical
  rw [plainOrdinary_assemble C plain dim hits]
  funext i
  exact Fin.append_left _ _ i

/-- In a square system a differentiable left inverse near a point
forces the derivative of the forward map to be invertible. -/
theorem invertible_of_local_inverse {q : ℕ} {f g : Space q → Space q} {x : Space q}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x))
    (back : g ∘ f =ᶠ[𝓝 x] id) : (fderiv ℝ f x).IsInvertible := by
  let A := fderiv ℝ f x
  have aux := fderiv_comp x dg df
  rw [back.fderiv_eq, fderiv_id] at aux
  have left (u : Space q) : fderiv ℝ g (f x) (A u) = u := DFunLike.congr_fun aux.symm u
  have inj : Function.Injective A.toLinearMap := by
    intro u v eq
    change A u = A v at eq
    rw [← left u, ← left v, eq]
  have surj := LinearMap.injective_iff_surjective.mp inj
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj), rfl⟩

#print axioms plainOrdinary_assemble
#print axioms plainOrdinary_square
#print axioms invertible_of_local_inverse

end Hilbert16.CleanRoom.Layout
