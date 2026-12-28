import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.OMinimal.Definability
import Hilbert16.SetCells.OMinimal.FiberEnumeration
import Hilbert16.SetCells.OMinimal.Statements
/-!
# Fiber frontiers and their repeated minima

For finitely many definable sets in `Space (n + 1)`, the points whose last
coordinate lies on the frontier of a fiber form a definable set `Y`. By
o-minimality of the line, every fiber of `Y` is finite. Removing the
smallest point of each fiber repeatedly gives definable sets, and their
fiberwise minima are definable functions on `Space n` enumerating the
fibers of `Y` in increasing order.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

theorem mem_fiber {n : ℕ} {A : Set (Space (n + 1))} {x : Space n} {t : ℝ} :
    t ∈ fiber A x ↔ (Fin.snoc x t : Space (n + 1)) ∈ A := Iff.rfl

/-- The frontier of a set of reals, by distances. -/
theorem mem_frontier_iff_real {F : Set ℝ} {t : ℝ} :
    t ∈ frontier F ↔ ∀ ε : ℝ, 0 < ε →
      (∃ s, s ∈ F ∧ s - t < ε ∧ t - s < ε) ∧ (∃ s, s ∉ F ∧ s - t < ε ∧ t - s < ε) := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, Metric.mem_closure_iff,
    Metric.mem_closure_iff]
  have hd (s : ℝ) (ε : ℝ) : dist t s < ε ↔ s - t < ε ∧ t - s < ε := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact and_comm
  constructor
  · rintro ⟨h1, h2⟩ ε hε
    obtain ⟨s, hs, hst⟩ := h1 ε hε
    obtain ⟨s', hs', hst'⟩ := h2 ε hε
    exact ⟨⟨s, hs, (hd s ε).mp hst⟩, ⟨s', hs', (hd s' ε).mp hst'⟩⟩
  · intro h
    refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
    · obtain ⟨s, hs, h⟩ := (h ε hε).1
      exact ⟨s, hs, (hd s ε).mpr h⟩
    · obtain ⟨s, hs, h⟩ := (h ε hε).2
      exact ⟨s, hs, (hd s ε).mpr h⟩

/-- The points whose last coordinate is on the frontier of the fiber are definable. -/
theorem def_fiberFrontier {n : ℕ} {A : Set (Space (n + 1))} (hA : GloballySubanalytic A) :
    Def (fun z : Space (n + 1) => z (Fin.last n) ∈ frontier (fiber A (Fin.init z))) := by
  refine Def.congr (P := fun z : Space (n + 1) => ∀ ε : ℝ, 0 < ε →
      (∃ s, (Fin.snoc (Fin.init z) s : Space (n + 1)) ∈ A ∧
        s - z (Fin.last n) < ε ∧ z (Fin.last n) - s < ε) ∧
      (∃ s, (Fin.snoc (Fin.init z) s : Space (n + 1)) ∉ A ∧
        s - z (Fin.last n) < ε ∧ z (Fin.last n) - s < ε)) ?_ ?_
  · refine Def.forall' ?_
    refine Def.imp (Def.lt (IsPoly.const 0) (IsPoly.coord _)) (Def.and ?_ ?_)
    · refine Def.exists' ?_
      refine Def.and ?_ (Def.and ?_ ?_)
      · exact Def.mem_snoc hA (F := fun j v => v (Fin.castSucc (Fin.castSucc (Fin.castSucc j))))
          (fun j => IsPoly.coord _) (IsPoly.coord _)
      · exact Def.lt (IsPoly.sub (IsPoly.coord _) (IsPoly.coord _)) (IsPoly.coord _)
      · exact Def.lt (IsPoly.sub (IsPoly.coord _) (IsPoly.coord _)) (IsPoly.coord _)
    · refine Def.exists' ?_
      refine Def.and ?_ (Def.and ?_ ?_)
      · exact (Def.mem_snoc hA (F := fun j v => v (Fin.castSucc (Fin.castSucc (Fin.castSucc j))))
          (fun j => IsPoly.coord _) (IsPoly.coord _)).not
      · exact Def.lt (IsPoly.sub (IsPoly.coord _) (IsPoly.coord _)) (IsPoly.coord _)
      · exact Def.lt (IsPoly.sub (IsPoly.coord _) (IsPoly.coord _)) (IsPoly.coord _)
  · intro z
    rw [mem_frontier_iff_real]
    rfl

/-- The fiber of a definable set over a point is a definable subset of the line. -/
theorem def_line_fiber {n : ℕ} {A : Set (Space (n + 1))} (hA : GloballySubanalytic A)
    (x : Space n) : GloballySubanalytic {y : Space 1 | y 0 ∈ fiber A x} :=
  Def.mem_snoc hA (F := fun j _ => x j) (fun j => IsPoly.const _) (IsPoly.coord 0)

/-- All fiber-frontier points of finitely many sets. -/
def frontierSet {n M : ℕ} (A : Fin M → Set (Space (n + 1))) : Set (Space (n + 1)) :=
  {z | ∃ i, z (Fin.last n) ∈ frontier (fiber (A i) (Fin.init z))}

theorem fiber_frontierSet {n M : ℕ} (A : Fin M → Set (Space (n + 1))) (x : Space n) :
    fiber (frontierSet A) x = ⋃ i, frontier (fiber (A i) x) := by
  ext t
  simp only [mem_fiber, frontierSet, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, mem_iUnion]

theorem globallySubanalytic_frontierSet {n M : ℕ} {A : Fin M → Set (Space (n + 1))}
    (hA : ∀ i, GloballySubanalytic (A i)) : GloballySubanalytic (frontierSet A) :=
  Def.exists_fin (fun i => def_fiberFrontier (hA i))

theorem finite_fiber_frontierSet {n M : ℕ} (hO : OMinimalLine)
    {A : Fin M → Set (Space (n + 1))} (hA : ∀ i, GloballySubanalytic (A i)) (x : Space n) :
    (fiber (frontierSet A) x).Finite := by
  rw [fiber_frontierSet]
  exact finite_iUnion (fun i => hO _ (def_line_fiber (hA i) x))

/-- Remove the smallest point of every fiber `j` times. -/
def lowerSet {n : ℕ} (Y : Set (Space (n + 1))) : ℕ → Set (Space (n + 1))
  | 0 => Y
  | j + 1 => {z | z ∈ lowerSet Y j ∧
      ∃ u, (Fin.snoc (Fin.init z) u : Space (n + 1)) ∈ lowerSet Y j ∧ u < z (Fin.last n)}

theorem fiber_lowerSet {n : ℕ} (Y : Set (Space (n + 1))) (j : ℕ) (x : Space n) :
    fiber (lowerSet Y j) x = dropLow (fiber Y x) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      ext t
      simp only [mem_fiber, lowerSet, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
      rw [← mem_fiber, ih]
      simp only [dropLow, mem_ofPred_eq]
      constructor
      · rintro ⟨ht, u, hu, hut⟩
        refine ⟨ht, u, ?_, hut⟩
        rw [← ih]
        exact hu
      · rintro ⟨ht, u, hu, hut⟩
        refine ⟨ht, u, ?_, hut⟩
        rw [← mem_fiber, ih]
        exact hu

theorem globallySubanalytic_lowerSet {n : ℕ} {Y : Set (Space (n + 1))}
    (hY : GloballySubanalytic Y) (j : ℕ) : GloballySubanalytic (lowerSet Y j) := by
  induction j with
  | zero => exact hY
  | succ j ih =>
      show Def (fun z : Space (n + 1) => z ∈ lowerSet Y j ∧
        ∃ u, (Fin.snoc (Fin.init z) u : Space (n + 1)) ∈ lowerSet Y j ∧ u < z (Fin.last n))
      refine Def.and (Def.of_set ih) (Def.exists' (Def.and ?_ ?_))
      · exact Def.mem_snoc ih (F := fun j w => w (Fin.castSucc (Fin.castSucc j)))
          (fun j => IsPoly.coord _) (IsPoly.coord _)
      · exact Def.lt (IsPoly.coord _) (IsPoly.coord _)

/-- The `j`-th smallest point of a fiber, and `0` when there is none. -/
noncomputable def fiberPoint {n : ℕ} (Y : Set (Space (n + 1))) (j : ℕ) (x : Space n) : ℝ :=
  sInf (fiber (lowerSet Y j) x)

/-- The base points whose fiber has more than `j` points. -/
def countAbove {n : ℕ} (Y : Set (Space (n + 1))) (j : ℕ) : Set (Space n) :=
  {x | (fiber (lowerSet Y j) x).Nonempty}

theorem globallySubanalytic_countAbove {n : ℕ} {Y : Set (Space (n + 1))}
    (hY : GloballySubanalytic Y) (j : ℕ) : GloballySubanalytic (countAbove Y j) :=
  (globallySubanalytic_lowerSet hY j).projection

theorem mem_countAbove_iff {n : ℕ} {Y : Set (Space (n + 1))} (hfin : ∀ x, (fiber Y x).Finite)
    (j : ℕ) (x : Space n) : x ∈ countAbove Y j ↔ j < (fiber Y x).ncard := by
  change (fiber (lowerSet Y j) x).Nonempty ↔ _
  rw [fiber_lowerSet]
  exact dropLow_nonempty_iff _ (hfin x) j

theorem fiberPoint_eq {n : ℕ} {Y : Set (Space (n + 1))} (hfin : ∀ x, (fiber Y x).Finite)
    (j : ℕ) (x : Space n) (hj : j < (fiber Y x).ncard) :
    fiberPoint Y j x = enumFin (fiber Y x) (hfin x) ⟨j, hj⟩ := by
  unfold fiberPoint
  rw [fiber_lowerSet]
  exact sInf_dropLow _ (hfin x) j hj

theorem fiberPoint_strictMono {n : ℕ} {Y : Set (Space (n + 1))}
    (hfin : ∀ x, (fiber Y x).Finite) (x : Space n) {i j : ℕ} (hij : i < j)
    (hj : j < (fiber Y x).ncard) : fiberPoint Y i x < fiberPoint Y j x := by
  rw [fiberPoint_eq hfin i x (by omega), fiberPoint_eq hfin j x hj]
  exact (enumFin _ (hfin x)).lt_iff_lt.mpr (show i < j from hij)

theorem mem_fiber_iff_fiberPoint {n : ℕ} {Y : Set (Space (n + 1))}
    (hfin : ∀ x, (fiber Y x).Finite) (x : Space n) (t : ℝ) :
    t ∈ fiber Y x ↔ ∃ j, j < (fiber Y x).ncard ∧ t = fiberPoint Y j x := by
  rw [mem_iff_exists_sInf_dropLow _ (hfin x)]
  unfold fiberPoint
  simp only [fiber_lowerSet]

/-- Each fiber point is a definable function on the whole base. -/
theorem globallySubanalyticOn_fiberPoint {n : ℕ} {Y : Set (Space (n + 1))}
    (hY : GloballySubanalytic Y) (hfin : ∀ x, (fiber Y x).Finite) (j : ℕ) :
    GloballySubanalyticOn univ (fiberPoint Y j) := by
  have hL := globallySubanalytic_lowerSet hY j
  have hdef : Def (fun z : Space (n + 1) =>
      (z ∈ lowerSet Y j ∧ ∀ u, (Fin.snoc (Fin.init z) u : Space (n + 1)) ∈ lowerSet Y j →
        z (Fin.last n) ≤ u) ∨
      ((∀ u, (Fin.snoc (Fin.init z) u : Space (n + 1)) ∉ lowerSet Y j) ∧
        z (Fin.last n) = 0)) := by
    refine Def.or (Def.and (Def.of_set hL) (Def.forall' (Def.imp ?_ ?_)))
      (Def.and (Def.forall' ?_) ?_)
    · exact Def.mem_snoc hL (F := fun j w => w (Fin.castSucc (Fin.castSucc j)))
        (fun j => IsPoly.coord _) (IsPoly.coord _)
    · exact Def.le (IsPoly.coord _) (IsPoly.coord _)
    · exact (Def.mem_snoc hL (F := fun j w => w (Fin.castSucc (Fin.castSucc j)))
        (fun j => IsPoly.coord _) (IsPoly.coord _)).not
    · exact Def.eq (IsPoly.coord _) (IsPoly.const 0)
  unfold GloballySubanalyticOn
  refine Def.congr hdef ?_
  intro z
  simp only [mem_univ, true_and]
  have hfinL : (fiber (lowerSet Y j) (Fin.init z)).Finite := by
    rw [fiber_lowerSet]
    exact (hfin _).subset (dropLow_subset _ j)
  have hz : z ∈ lowerSet Y j ↔ z (Fin.last n) ∈ fiber (lowerSet Y j) (Fin.init z) := by
    rw [mem_fiber, Fin.snoc_init_self]
  unfold fiberPoint
  constructor
  · rintro (⟨hzL, hmin⟩ | ⟨hempty, hzero⟩)
    · have hmem := hz.mp hzL
      refine le_antisymm ?_ (csInf_le hfinL.bddBelow hmem)
      exact le_csInf ⟨_, hmem⟩ (fun u hu => hmin u hu)
    · have he : fiber (lowerSet Y j) (Fin.init z) = ∅ := by
        ext u
        simp only [mem_fiber, mem_empty_iff_false, iff_false]
        exact hempty u
      rw [he, Real.sInf_empty, hzero]
  · intro hzeq
    by_cases hne : (fiber (lowerSet Y j) (Fin.init z)).Nonempty
    · left
      have hmem := hne.csInf_mem hfinL
      rw [← hzeq] at hmem
      refine ⟨hz.mpr hmem, fun u hu => ?_⟩
      rw [hzeq]
      exact csInf_le hfinL.bddBelow hu
    · right
      rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨fun u hu => ?_, ?_⟩
      · have : u ∈ fiber (lowerSet Y j) (Fin.init z) := hu
        rw [hne] at this
        exact this
      · rw [hzeq, hne, Real.sInf_empty]

end Hilbert16.SetCells.OMinimal
