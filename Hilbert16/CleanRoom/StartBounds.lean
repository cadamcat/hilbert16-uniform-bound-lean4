import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.IdentityBounds
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartLayout
/-! # Power bounds for the augmented starting chart

The source and image radii at this prefix can use the same exponent.
The square is the identity and the list of records is empty. The
radius is tested at the transported point of the selected sequence.
Source: `05-elimination.tex:84–98,413–435,495–506,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

/-- Holding the original free variables fixed does not increase distance. -/
theorem Layout.assemble_dist {C : Segment X I E} (L : Layout C e r) (a : ℕ)
    (x y : Space (X.n + e)) : dist (L.assemble a x) (L.assemble a y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  obtain ⟨i, rfl⟩ := L.perm.surjective i
  simp only [assemble, Equiv.symm_apply_apply]
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact dist_le_pi_dist x y i
  | right i => simp only [Fin.append_right, dist_self]; exact dist_nonneg

theorem Layout.assemble_free {C : Segment X I E} (L : Layout C e r) (a : ℕ)
    (x y : Space (X.n + e)) (j : Fin X.k) :
    L.assemble a x (Fin.natAdd E.n (C.oldFree j)) =
      L.assemble a y (Fin.natAdd E.n (C.oldFree j)) := by
  rw [← L.old]
  simp only [assemble, Equiv.symm_apply_apply, Fin.append_right]

def Powers.start (p : ℕ) : Powers := ⟨p, 0, fun _ => 0, fun _ => 0, p, p, fun _ => 0⟩

/-- A square that still reads the independent variables in order.
Its inverse has the same power radius as the available source room. -/
theorem Layout.boundsAt_identity {C : Segment X I E} (M : Layout C e 0)
    {ρ : ℕ → ℝ} {pw : ℕ} (order : ℕ) {time : ℕ → ℕ} {point : ℕ → Space (X.n + e)}
    {q : ℕ → Space (E.n + E.k)} (square_id : ∀ a, M.square a = id)
    (center : ∀ᶠ i in atTop, M.assemble (time i) (point i) = q i)
    (room : RoomIn q ρ pw (frozenSlice C.oldFree q) E.field.core.realDomain) :
    M.boundsAt time point ρ order (Powers.start pw) none := by
  obtain ⟨c, hc, domain⟩ := room
  have empty (a : ℕ) : M.output a = 0 := by
    funext z i
    exact Fin.elim0 i
  refine ⟨c, c, c, 1, hc, hc, hc, one_pos, ?_⟩
  filter_upwards [domain, center] with i hi hcenter
  let z := point i
  let a := time i
  let w := ρ i
  have ball_in : ball z (c * w ^ pw) ⊆ M.domain a := by
    intro x hx
    apply hi
    constructor
    · rw [mem_ball, ← hcenter]
      exact lt_of_le_of_lt (M.assemble_dist a x z) hx
    · intro j
      rw [← hcenter]
      exact M.assemble_free a x z j
  dsimp only [Powers.start]
  simp only [square_id, empty, pow_zero, mul_one, inv_one]
  have invert : (fderiv ℝ (id : Space (X.n + e) → _) z).IsInvertible ∧
      ‖(fderiv ℝ (id : Space (X.n + e) → _) z).inverse‖ ≤ 1 := by
    have eq : fderiv ℝ (id : Space (X.n + e) → _) z =
        (ContinuousLinearEquiv.refl ℝ (Space (X.n + e))).toContinuousLinearMap :=
      fderiv_id
    rw [eq]
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [ContinuousLinearMap.inverse_equiv]
    exact ContinuousLinearMap.norm_id_le
  have inverse : PowerInverse (M.square a) z w (c * w ^ pw) (c * w ^ pw)
      1 order 0 (fun _ => 0) 1 := by
    rw [square_id]
    exact identityInverse z w (c * w ^ pw) order
  refine ⟨ball_in, ball_in, ?_, invert.1, invert.2, inverse, ?_⟩
  · intro y _ j hj high
    constructor
    · have h := (identityInverse y w 1 (max order 2)).derivative_bound j hj high y
        (mem_ball_self one_pos)
      simpa only [identityInverse, pow_zero, inv_one, mul_one] using h
    · change ‖iteratedFDeriv ℝ j (fun _ : Space (X.n + e) =>
        (0 : Space 0)) y‖ ≤ 1
      rw [iteratedFDeriv_const_of_ne (Nat.ne_of_gt hj)]
      simp
  · intro p h
    contradiction

namespace Segment

variable (C : Segment X I E)

def startPoint (i : ℕ) : Space (X.n + C.retention.addedCount) :=
  fun l => C.hitAt I C.earlier i (C.startLayout.perm (Fin.castAdd X.k l))

theorem startLayout_bounds {ρ : ℕ → ℝ} {pw : ℕ} (order : ℕ)
    (center : ∀ᶠ i in atTop, C.startLayout.assemble (I.indexAt E C.earlier i) (C.startPoint i) =
      C.hitAt I C.earlier i) (room : C.HitRoom I C.earlier ρ pw) :
    C.startLayout.boundsAt (I.indexAt E C.earlier) C.startPoint (C.hitScale ρ)
      order (Powers.start pw) none := by
  refine C.startLayout.boundsAt_identity order C.startLayout_square center ?_
  unfold HitRoom at room
  rw [funext (C.hitSlice_eq C.earlier rfl)] at room
  exact room

end Segment

#print axioms Layout.assemble_dist
#print axioms Layout.assemble_free
#print axioms Layout.boundsAt_identity
#print axioms Segment.startLayout_bounds

end Hilbert16.CleanRoom
