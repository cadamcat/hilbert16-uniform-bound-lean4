import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.OMinimal.Definability
import Hilbert16.SetCells.OMinimal.FiberSets
import Hilbert16.SetCells.OMinimal.Statements
/-!
# Good points of a family of finite fibers

Let `Y ⊆ Space (d + 1)` have finite fibers. A base point `x` is good when,
near `x`, the fibers stay in a bounded interval, every value `r` outside
the fiber over `x` has a neighborhood avoided by the nearby fibers, and
every value `r` in the fiber over `x` is, for all small radii, within that
radius of exactly one point of each nearby fiber. Being good is a
first-order condition, so good points form a definable set.

If near `x` the fibers are the values of finitely many continuous
functions, distinct at `x`, then `x` is good.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

/-- `x'` lies in the open box of radius `η` around `x`. -/
def InBox {d : ℕ} (x x' : Space d) (η : ℝ) : Prop :=
  ∀ k, x' k - x k < η ∧ x k - x' k < η

/-- `t` lies within `ε` of `r`. -/
def Near (r t ε : ℝ) : Prop := t - r < ε ∧ r - t < ε

theorem near_iff {r t ε : ℝ} : Near r t ε ↔ |t - r| < ε := abs_sub_lt_iff.symm

theorem inBox_iff {d : ℕ} {x x' : Space d} {η : ℝ} (hη : 0 < η) :
    InBox x x' η ↔ dist x' x < η := by
  rw [dist_pi_lt_iff hη]
  simp only [InBox, Real.dist_eq, abs_sub_lt_iff]

theorem InBox.mono {d : ℕ} {x x' : Space d} {η η' : ℝ} (h : InBox x x' η) (hη : η ≤ η') :
    InBox x x' η' := fun k => ⟨lt_of_lt_of_le (h k).1 hη, lt_of_lt_of_le (h k).2 hη⟩

theorem Near.mono {r t ε ε' : ℝ} (h : Near r t ε) (hε : ε ≤ ε') : Near r t ε' :=
  ⟨lt_of_lt_of_le h.1 hε, lt_of_lt_of_le h.2 hε⟩

theorem inBox_self {d : ℕ} (x : Space d) {η : ℝ} (hη : 0 < η) : InBox x x η :=
  fun k => by simp only [sub_self]; exact ⟨hη, hη⟩

/-- Nearby fibers avoid a neighborhood of `r`. -/
def EmptyNear {d : ℕ} (Y : Set (Space (d + 1))) (x : Space d) (r : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ x' : Space d, InBox x x' η → ∀ t : ℝ, Near r t η → t ∉ fiber Y x'

/-- For all small radii, nearby fibers have exactly one point that close to `r`. -/
def SingleNear {d : ℕ} (Y : Set (Space (d + 1))) (x : Space d) (r : ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ η : ℝ, 0 < η ∧
    ∀ x' : Space d, InBox x x' η → ∃ t : ℝ, Near r t ε ∧ t ∈ fiber Y x' ∧
      ∀ t' : ℝ, Near r t' ε → t' ∈ fiber Y x' → t' = t

/-- Nearby fibers stay in a bounded interval. -/
def BoundedNear {d : ℕ} (Y : Set (Space (d + 1))) (x : Space d) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ η : ℝ, 0 < η ∧
    ∀ x' : Space d, InBox x x' η → ∀ t : ℝ, t ∈ fiber Y x' → Near 0 t R

/-- A good base point. -/
def GoodPt {d : ℕ} (Y : Set (Space (d + 1))) (x : Space d) : Prop :=
  BoundedNear Y x ∧
    ∀ r : ℝ, (r ∉ fiber Y x → EmptyNear Y x r) ∧ (r ∈ fiber Y x → SingleNear Y x r)

namespace Def

theorem inBox {n d : ℕ} {X X' : Space n → Space d} {η : Space n → ℝ}
    (hX : ∀ k, IsPoly (fun v => X v k)) (hX' : ∀ k, IsPoly (fun v => X' v k))
    (hη : IsPoly η) : Def (fun v => InBox (X v) (X' v) (η v)) :=
  (forall_fin (fun k => and (lt ((hX' k).sub (hX k)) hη) (lt ((hX k).sub (hX' k)) hη))).congr
    (fun _ => Iff.rfl)

theorem near {n : ℕ} {r t ε : Space n → ℝ} (hr : IsPoly r) (ht : IsPoly t) (hε : IsPoly ε) :
    Def (fun v => Near (r v) (t v) (ε v)) :=
  (and (lt (ht.sub hr) hε) (lt (hr.sub ht) hε)).congr (fun _ => Iff.rfl)

theorem memFiber {n d : ℕ} {Y : Set (Space (d + 1))} (hY : GloballySubanalytic Y)
    {X : Space n → Space d} {T : Space n → ℝ} (hX : ∀ k, IsPoly (fun v => X v k))
    (hT : IsPoly T) : Def (fun v => T v ∈ fiber Y (X v)) :=
  (mem_snoc hY (F := fun k v => X v k) hX hT).congr (fun _ => Iff.rfl)

end Def

/-- Coordinates of nested initial blocks are polynomial. -/
syntax "is_coord" : tactic
macro_rules
  | `(tactic| is_coord) => `(tactic| first
      | exact fun _ => IsPoly.coord _
      | exact IsPoly.coord _
      | exact IsPoly.const _)

/-- Good points form a definable set. -/
theorem def_goodPt {d : ℕ} {Y : Set (Space (d + 1))} (hY : GloballySubanalytic Y) :
    Def (fun x : Space d => GoodPt Y x) := by
  unfold GoodPt BoundedNear EmptyNear SingleNear
  refine Def.and ?_ (Def.forall' (Def.and (Def.imp (Def.memFiber hY ?_ ?_).not ?_)
    (Def.imp (Def.memFiber hY ?_ ?_) ?_)))
  · refine Def.exists' (Def.and (Def.lt (IsPoly.const 0) (IsPoly.coord _)) ?_)
    refine Def.exists' (Def.and (Def.lt (IsPoly.const 0) (IsPoly.coord _)) ?_)
    refine Def.forallBlock (Def.imp (Def.inBox ?_ ?_ ?_) ?_)
    · is_coord
    · is_coord
    · is_coord
    refine Def.forall' (Def.imp (Def.memFiber hY ?_ ?_) (Def.near ?_ ?_ ?_))
    all_goals is_coord
  · is_coord
  · is_coord
  · refine Def.exists' (Def.and (Def.lt (IsPoly.const 0) (IsPoly.coord _)) ?_)
    refine Def.forallBlock (Def.imp (Def.inBox ?_ ?_ ?_) ?_)
    · is_coord
    · is_coord
    · is_coord
    refine Def.forall' (Def.imp (Def.near ?_ ?_ ?_) (Def.memFiber hY ?_ ?_).not)
    all_goals is_coord
  · is_coord
  · is_coord
  · refine Def.exists' (Def.and (Def.lt (IsPoly.const 0) (IsPoly.coord _)) ?_)
    refine Def.forall' (Def.imp (Def.lt (IsPoly.const 0) (IsPoly.coord _))
      (Def.imp (Def.le (IsPoly.coord _) (IsPoly.coord _)) ?_))
    refine Def.exists' (Def.and (Def.lt (IsPoly.const 0) (IsPoly.coord _)) ?_)
    refine Def.forallBlock (Def.imp (Def.inBox ?_ ?_ ?_) ?_)
    · is_coord
    · is_coord
    · is_coord
    refine Def.exists' (Def.and (Def.near ?_ ?_ ?_) (Def.and (Def.memFiber hY ?_ ?_) ?_))
    · is_coord
    · is_coord
    · is_coord
    · is_coord
    · is_coord
    refine Def.forall' (Def.imp (Def.near ?_ ?_ ?_) (Def.imp (Def.memFiber hY ?_ ?_)
      (Def.eq ?_ ?_)))
    all_goals is_coord

end Hilbert16.SetCells.OMinimal
