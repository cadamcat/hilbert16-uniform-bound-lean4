import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Cut radii about the germ point

A neighbourhood `V` of the germ point contains the closed ball about the germ of twice its cut
radius. A finite list of sets has the least cut radius of its sets, and at most one. These radii
are fixed functions of the sets: the same set always gives the same radius, and a longer list a
smaller one.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set Metric
open scoped Topology

variable {n : ℕ}

/-- The least of a finite list of radii and of one. -/
def minRadius (L : List ℝ) : ℝ :=
  L.foldr min 1

theorem minRadius_le_one (L : List ℝ) : minRadius L ≤ 1 := by
  induction L with
  | nil => exact le_rfl
  | cons r L ih => exact (min_le_right _ _).trans ih

theorem minRadius_le {L : List ℝ} {r : ℝ} (h : r ∈ L) : minRadius L ≤ r := by
  induction L with
  | nil => cases h
  | cons s L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem minRadius_pos {L : List ℝ} (h : ∀ r ∈ L, 0 < r) : 0 < minRadius L := by
  induction L with
  | nil => exact one_pos
  | cons s L ih =>
    exact lt_min (h s List.mem_cons_self) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem le_minRadius {L : List ℝ} {d : ℝ} (h1 : d ≤ 1) (h : ∀ r ∈ L, d ≤ r) :
    d ≤ minRadius L := by
  induction L with
  | nil => exact h1
  | cons s L ih =>
    exact le_min (h s List.mem_cons_self) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- A list containing every radius of another has the smaller least radius. -/
theorem minRadius_anti {L L' : List ℝ} (h : ∀ r ∈ L, r ∈ L') : minRadius L' ≤ minRadius L :=
  le_minRadius (minRadius_le_one L') fun r hr => minRadius_le (h r hr)

/-- A distance below `c` times one and below `c` times every radius of the list is below `c` times
the least radius. -/
theorem lt_mul_minRadius {L : List ℝ} {c d : ℝ} (hc : 0 < c) (h1 : d < c)
    (h : ∀ r ∈ L, d < c * r) : d < c * minRadius L := by
  induction L with
  | nil => simpa [minRadius] using h1
  | cons s L ih =>
    have hs := h s List.mem_cons_self
    have hL := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    show d < c * min s (minRadius L)
    rw [mul_min_of_nonneg _ _ hc.le]
    exact lt_min hs hL

open Classical in
/-- The cut radius of a set about the germ point: a quarter of a radius whose ball about the germ
lies in the set, when the set is a neighbourhood of the germ, and one otherwise. -/
def cutRadius (b : Space n) (V : Set (ComplexSpace n)) : ℝ :=
  if h : V ∈ 𝓝 (fun j => (b j : ℂ)) then (Metric.mem_nhds_iff.mp h).choose / 4 else 1

theorem cutRadius_pos (b : Space n) (V : Set (ComplexSpace n)) : 0 < cutRadius b V := by
  unfold cutRadius
  split_ifs with h
  · exact div_pos (Metric.mem_nhds_iff.mp h).choose_spec.1 (by norm_num)
  · exact one_pos

/-- A neighbourhood of the germ contains the closed ball of twice its cut radius. -/
theorem closedBall_cutRadius_subset {b : Space n} {V : Set (ComplexSpace n)}
    (hV : V ∈ 𝓝 (fun j => (b j : ℂ))) :
    closedBall (fun j => (b j : ℂ)) (2 * cutRadius b V) ⊆ V := by
  unfold cutRadius
  rw [dif_pos hV]
  obtain ⟨hε, hball⟩ := (Metric.mem_nhds_iff.mp hV).choose_spec
  exact (closedBall_subset_ball (by linarith)).trans hball

/-- The least cut radius of a finite list of sets, and at most one. -/
def listCutRadius (b : Space n) (L : List (Set (ComplexSpace n))) : ℝ :=
  minRadius (L.map (cutRadius b))

theorem listCutRadius_pos (b : Space n) (L : List (Set (ComplexSpace n))) :
    0 < listCutRadius b L :=
  minRadius_pos fun r hr => by
    obtain ⟨V, _, rfl⟩ := List.mem_map.mp hr
    exact cutRadius_pos b V

theorem listCutRadius_le_one (b : Space n) (L : List (Set (ComplexSpace n))) :
    listCutRadius b L ≤ 1 :=
  minRadius_le_one _

theorem listCutRadius_le {b : Space n} {L : List (Set (ComplexSpace n))}
    {V : Set (ComplexSpace n)} (h : V ∈ L) : listCutRadius b L ≤ cutRadius b V :=
  minRadius_le (List.mem_map.mpr ⟨V, h, rfl⟩)

/-- A list containing every set of another has the smaller least cut radius. -/
theorem listCutRadius_anti {b : Space n} {L L' : List (Set (ComplexSpace n))}
    (h : ∀ V ∈ L, V ∈ L') : listCutRadius b L' ≤ listCutRadius b L :=
  minRadius_anti fun r hr => by
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hr
    exact List.mem_map.mpr ⟨V, h V hV, rfl⟩

end Hilbert16.OrdinaryPacketPackages
