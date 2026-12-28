import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
/-! # The ordinary coordinate permutation of a full-dimensional layout -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open ContinuousLinearMap

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} {r : ℕ}
  (L : Layout C 0 r)

/-- When all the free inputs are original free inputs, an active
coordinate of the layout is necessarily an ordinary coordinate. -/
theorem ordinary_position (surj : Function.Surjective C.oldFree) (i : Fin (X.n+0)) :
    (L.perm (Fin.castAdd X.k i)).val < E.n := by
  by_contra! h
  let j : Fin E.k := ⟨(L.perm (Fin.castAdd X.k i)).val-E.n,by have lt := (L.perm (Fin.castAdd X.k i)).isLt; omega⟩
  have eq : L.perm (Fin.castAdd X.k i) = Fin.natAdd E.n j := by
    apply Fin.ext
    dsimp [j]
    omega
  obtain ⟨a,ha⟩ := surj j
  rw [← ha,← L.old] at eq
  have bad := congrArg Fin.val (L.perm.injective eq)
  simp only [Fin.val_castAdd,Fin.val_natAdd] at bad
  have := i.isLt
  omega

/-- The active ordering at a square fixed-ordinary-dimension
layout is a genuine permutation of the ordinary coordinates. -/
def ordinaryPerm (surj : Function.Surjective C.oldFree) (dim : E.n = X.n) :
    Fin (X.n+0) ≃ Fin (E.n+0) := by
  let f (i : Fin (X.n+0)) : Fin (E.n+0) := ⟨(L.perm (Fin.castAdd X.k i)).val,by simpa using L.ordinary_position surj i⟩
  have inj : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    have permEq : L.perm (Fin.castAdd X.k i) = L.perm (Fin.castAdd X.k j) := by
      apply Fin.ext
      have read := congrArg (fun j : Fin (E.n+0) => j.val) eq
      exact read
    have read := congrArg (fun j : Fin ((X.n+0)+X.k) => j.val) (L.perm.injective permEq)
    exact read
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [dim]⟩)

theorem ordinaryPerm_read (surj : Function.Surjective C.oldFree) (dim : E.n = X.n)
    (i : Fin (X.n+0)) :
    Fin.castAdd E.k (Fin.cast (Nat.add_zero E.n) (L.ordinaryPerm surj dim i)) = L.perm (Fin.castAdd X.k i) :=
  Fin.ext rfl

/-- Re-express ordinary output variables in the active ordering of
the completed layout. Both linear maps have operator norm at most one. -/
theorem ordinary_reindex (surj : Function.Surjective C.oldFree) (dim : E.n = X.n) :
    ∃ (Q : Space (E.n+0) →L[ℝ] Space (X.n+0)) (R : Space (X.n+0) →L[ℝ] Space (E.n+0)),
      Q.IsInvertible ∧ Q.inverse = R ∧ ‖Q‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧
      ∀ z i, Q z i = z (L.ordinaryPerm surj dim i) := by
  let σ := L.ordinaryPerm surj dim
  let Q := coordinateSelector (𝕜 := ℝ) σ
  let R := coordinateSelector (𝕜 := ℝ) σ.symm
  have right : Q ∘L R = .id ℝ (Space (X.n+0)) := by
    apply ContinuousLinearMap.ext
    intro x
    funext i
    exact congrArg x (σ.symm_apply_apply i)
  have left : R ∘L Q = .id ℝ (Space (E.n+0)) := by
    apply ContinuousLinearMap.ext
    intro x
    funext i
    exact congrArg x (σ.apply_symm_apply i)
  have normBound {a d : ℕ} (e : Fin d → Fin a) : ‖coordinateSelector (𝕜 := ℝ) e‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i
    exact norm_le_pi_norm x (e i)
  exact ⟨Q,R,IsInvertible.of_inverse right left,inverse_eq right left,normBound σ,normBound σ.symm,fun _ _ => rfl⟩

/-- Changing into the active ordering and assembling with the fixed
free inputs gives exactly the desired ordinary point and the free
coordinates of the actual completed anchor. -/
theorem assemble_ordinary_reindex (surj : Function.Surjective C.oldFree) (dim : E.n = X.n)
    (hits : C.Hits) (a : ℕ) (z : Space (E.n+0)) :
    L.assemble a (fun i => z (L.ordinaryPerm surj dim i)) =
      Fin.append (sourceBlock z) (E.field.freeInput (E.anchors.point a)) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨j,hj⟩ := (L.ordinaryPerm surj dim).surjective (Fin.castAdd 0 i)
    have eq := L.ordinaryPerm_read surj dim j
    rw [hj] at eq
    have read : Fin.cast (Nat.add_zero E.n) (Fin.castAdd 0 i) = i := Fin.ext rfl
    rw [read] at eq
    calc
      L.assemble a (fun i => z (L.ordinaryPerm surj dim i)) (Fin.castAdd E.k i) = z (L.ordinaryPerm surj dim j) := by
        rw [eq,Layout.assemble,Equiv.symm_apply_apply,Fin.append_left]
      _ = _ := by rw [hj,Fin.append_left]; rfl
  | right i =>
    obtain ⟨j,rfl⟩ := surj i
    rw [L.assemble_free a _ (L.anchor a),L.assemble_anchor hits,Fin.append_right]
    rfl

#print axioms ordinary_position
#print axioms ordinaryPerm_read
#print axioms ordinary_reindex
#print axioms assemble_ordinary_reindex

end Hilbert16.CleanRoom.Layout
