import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.SolveAnchor
/-! # Frozen slices through single steps

The points whose old free inputs are those of the anchor form a convex
set containing the anchor. Moves and regular solves keep every free
input, so they carry the frozen points of the new chart to the frozen
points of the old one. Source: `05-elimination.tex:96–98,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem frozenSlice_anchor {n k k₀ : ℕ} (free : Fin k₀ → Fin k) (a : ℕ → Space (n + k)) (i : ℕ) :
    a i ∈ frozenSlice free a i := fun _ => rfl

theorem frozenSlice_convex {n k k₀ : ℕ} (free : Fin k₀ → Fin k) (a : ℕ → Space (n + k)) (i : ℕ) :
    Convex ℝ (frozenSlice free a i) := by
  intro x hx y hy s t hs ht hst j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hx j, hy j, ← add_mul, hst, one_mul]

/-- A move carries frozen points to frozen points. -/
theorem frozen_move_into {n l k k₀ : ℕ} {b : Space n} {c : Space l} (M : Move b c)
    (free : Fin k₀ → Fin k) (a : ℕ → Space (n + k)) (a' : ℕ → Space (l + k))
    (moved : a' = M.sample k a) (kept : ∀ i, M.input k (M.sample k a i) = a i) (i : ℕ) :
    ∀ y ∈ frozenSlice free a' i, M.input k y ∈ frozenSlice free a i := by
  subst moved
  intro y hy j
  have e : y (Fin.natAdd l (free j)) = M.sample k a i (Fin.natAdd l (free j)) := hy j
  show M.input k y (Fin.natAdd n (free j)) = a i (Fin.natAdd n (free j))
  rw [Move.input_free, e, ← Move.input_free M (M.sample k a i), kept]

/-- A regular solve carries frozen points, with the unknown of the
anchor reinserted, to frozen points. -/
theorem frozen_implicit_into {n q k k₀ : ℕ} (free : Fin k₀ → Fin k)
    (a : ℕ → Space ((n + q) + k)) (s : ℕ → ℕ) (a' : ℕ → Space (n + k))
    (erased : a' = fun i => eraseGraphState (a (s i))) (i : ℕ) :
    ∀ y ∈ frozenSlice free a' i,
      realOrdinaryGraphInput y (Stage.graphState (a (s i))) ∈ frozenSlice free a (s i) := by
  subst erased
  intro y hy j
  have e : y (Fin.natAdd n (free j)) = eraseGraphState (a (s i)) (Fin.natAdd n (free j)) := hy j
  simp only [eraseGraphState, Fin.append_right] at e
  show realOrdinaryGraphInput y (Stage.graphState (a (s i))) (Fin.natAdd (n + q) (free j)) =
    a (s i) (Fin.natAdd (n + q) (free j))
  simp only [realOrdinaryGraphInput, packetFreeInput, Fin.append_right]
  exact e

#print axioms frozenSlice_anchor
#print axioms frozenSlice_convex
#print axioms frozen_move_into
#print axioms frozen_implicit_into

end Hilbert16.CleanRoom
