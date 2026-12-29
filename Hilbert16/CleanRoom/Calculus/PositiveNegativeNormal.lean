import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
/-! # Normalizing a decay against the join cost

A deleted child bounded by `K exp (-c V_j)` with the join cost `V_j` is normalized against the band scale: on the owning
fringe `Re Z_j ≤ 2 ε_j V_j`, so once the angle is small against `c` and `V_j` is large against `log K`, the bound is at
most `exp (-κ Re Z_j)` for a fixed `κ`. Along a sequence with angles tending to zero and join costs tending to infinity
this holds eventually. Source: `04-calculus.tex:504–534`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Topology

/-- A decay `K exp (-c V)` is at most `exp (-κ S)` when `0 ≤ S ≤ 2 ε V`, the angle term `max κ 0 * (2 ε)` is at most
`c / 2`, and `2 log K ≤ c V`. -/
theorem le_normalized_of_decay {K c V S κ ε : ℝ} (hK : 0 < K) (hS0 : 0 ≤ S) (hS : S ≤ 2 * ε * V)
    (hε : 0 ≤ ε) (hV : 0 ≤ V) (hκ : max κ 0 * (2 * ε) ≤ c / 2) (large : 2 * Real.log K ≤ c * V) :
    K * Real.exp (-c * V) ≤ Real.exp (-κ * S) := by
  have h1 : K * Real.exp (-c * V) = Real.exp (Real.log K - c * V) := by
    rw [Real.exp_sub, Real.exp_log hK, div_eq_mul_inv, ← Real.exp_neg]
    ring_nf
  rw [h1]
  apply Real.exp_le_exp.mpr
  have h2 : κ * S ≤ max κ 0 * S := mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
  have h3 : max κ 0 * S ≤ max κ 0 * (2 * ε * V) := mul_le_mul_of_nonneg_left hS (le_max_right _ _)
  have h4 : max κ 0 * (2 * ε * V) = max κ 0 * (2 * ε) * V := by ring
  have h5 : max κ 0 * (2 * ε) * V ≤ c / 2 * V := mul_le_mul_of_nonneg_right hκ hV
  nlinarith

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}

/-- Angles of a configuration below `x` bound every angle of the tests of its response by `x`. -/
theorem CoreConfiguration.epsilon_le_of_anglesBelow (c : CoreConfiguration D continuation room words) {x : ℝ}
    (angles : c.AnglesBelow x) (i : c.ι) (j : Fin m) : (c.O.family.test i).geometry.epsilon j ≤ x := by
  have guard := (c.O.family.test i).join_epsilon_guard j
  by_cases hj : j ∈ c.request'.retainedJoins
  · exact guard.trans ((c.working.2.2.2.2.2.1 j).trans (angles.1 j hj))
  · exact guard.trans (angles.2 j hj)

/-- The normalizing exponents `budget + 2 - a` of the deleted children are bounded uniformly over all configurations
for one choice of words: the transitions of the requests are those of the words or have budget at most `1`, and the
negative children of the zero prefixes form a finite set. -/
theorem exists_kappa_bound (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) :
    ∃ κmax : ℝ, ∀ (c : CoreConfiguration D continuation room words) (p : c.Point),
      ∀ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms, a < 0 → p.t.budget + 2 - a ≤ κmax := by
  classical
  set Bb : ℝ := max 1 ((words.transitions.map (·.budget)).foldr max 0)
  have fin : (⋃ sign : Bool, ⋃ j : Fin m, (C.tree.children sign j 0 ∩ Set.Iic 0)).Finite :=
    Set.finite_iUnion fun sign => Set.finite_iUnion fun j => C.tree.children_left_finite sign j 0 0
  obtain ⟨L, hL⟩ := fin.bddBelow
  refine ⟨Bb + 2 - L, fun c p a ha hneg => ?_⟩
  have hbudget : p.t.budget ≤ Bb := by
    rcases p.selected with h | h
    · have h' : p.t ∈ words.transitions := c.before.transitions ▸ h
      exact (le_foldr_max _ _ (List.mem_map.mpr ⟨p.t, h', rfl⟩)).trans (le_max_right _ _)
    · exact h.trans (le_max_left _ _)
  have hchild : a ∈ C.tree.children p.t.sign p.t.band p.t.prefixValues :=
    ((((D.plan c.Q).truncation p.t p.ht).exact_terms a).mp ha).1
  rw [p.zero] at hchild
  have hLa : L ≤ a := hL (Set.mem_iUnion.mpr ⟨p.t.sign, Set.mem_iUnion.mpr ⟨p.t.band, ⟨hchild, hneg.le⟩⟩⟩)
  linarith

end Hilbert16.CleanRoom
