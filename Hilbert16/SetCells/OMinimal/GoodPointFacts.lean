import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.OMinimal.FiberEnumeration
import Hilbert16.SetCells.OMinimal.GoodPoints
import Hilbert16.SetCells.OMinimal.Statements
/-!
# Local behavior of fibers at good points

If near a point the fibers are the values of finitely many continuous
functions that are distinct at the point, the point is good. At a good
point the number of fiber points is locally constant: the bounded window
of the fiber splits into small intervals around the points of the fiber,
each met by exactly one point of every nearby fiber, and a compact rest
covered by finitely many intervals that nearby fibers avoid.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

/-- A finite family of positive reals has a positive lower bound. -/
theorem exists_pos_le_fintype {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ a i := by
  classical
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨Finset.univ.inf' hne a, (Finset.lt_inf'_iff hne).mpr (fun i _ => ha i),
      fun i => Finset.inf'_le a (Finset.mem_univ i)⟩
  · refine ⟨1, one_pos, fun i => absurd ⟨i, Finset.mem_univ i⟩ hne⟩

/-- Continuity at a point, in box form. -/
theorem exists_box_of_continuousAt {d : ℕ} {f : Space d → ℝ} {x : Space d}
    (hf : ContinuousAt f x) {γ : ℝ} (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x', InBox x x' η → |f x' - f x| < γ := by
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.mp hf γ hγ
  refine ⟨η, hη, fun x' hx' => ?_⟩
  have := h ((inBox_iff hη).mp hx')
  rwa [Real.dist_eq] at this

/-- A box inside an open set. -/
theorem exists_box_subset {d : ℕ} {U : Set (Space d)} (hU : IsOpen U) {x : Space d}
    (hx : x ∈ U) : ∃ η : ℝ, 0 < η ∧ ∀ x', InBox x x' η → x' ∈ U := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU x hx
  exact ⟨η, hη, fun x' hx' => hball ((inBox_iff hη).mp hx')⟩

/-- Simultaneous continuity of finitely many functions, in box form. -/
theorem exists_box_of_continuousAt_fin {d k : ℕ} {ξ : Fin k → Space d → ℝ} {x : Space d}
    (hξ : ∀ j, ContinuousAt (ξ j) x) {γ : ℝ} (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x', InBox x x' η → ∀ j, |ξ j x' - ξ j x| < γ := by
  choose η hη h using fun j => exists_box_of_continuousAt (hξ j) hγ
  obtain ⟨η₀, hη₀, hle⟩ := exists_pos_le_fintype η hη
  exact ⟨η₀, hη₀, fun x' hx' j => h j x' (hx'.mono (hle j))⟩

/-- Points over finitely many continuous branches, distinct at the point, are good. -/
theorem goodPt_of_branches {d k : ℕ} {Y : Set (Space (d + 1))} {U : Set (Space d)}
    (hU : IsOpen U) {x : Space d} (hx : x ∈ U) (ξ : Fin k → Space d → ℝ)
    (hcont : ∀ j, ContinuousAt (ξ j) x) (hinj : Function.Injective (fun j => ξ j x))
    (hfib : ∀ x' ∈ U, ∀ t, t ∈ fiber Y x' ↔ ∃ j, t = ξ j x') : GoodPt Y x := by
  obtain ⟨ηU, hηU, hboxU⟩ := exists_box_subset hU hx
  refine ⟨?_, fun r => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨η₁, hη₁, h₁⟩ := exists_box_of_continuousAt_fin hcont one_pos
    have hR : 0 < 1 + ∑ j, |ξ j x| := by
      have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (ξ j x))
      linarith
    refine ⟨_, hR, min ηU η₁, lt_min hηU hη₁, fun x' hx' t ht => ?_⟩
    obtain ⟨j, rfl⟩ := (hfib x' (hboxU x' (hx'.mono (min_le_left _ _))) t).mp ht
    rw [near_iff, sub_zero]
    have h1 := h₁ x' (hx'.mono (min_le_right _ _)) j
    have h2 : |ξ j x| ≤ ∑ j, |ξ j x| :=
      Finset.single_le_sum (f := fun j => |ξ j x|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 := abs_sub_abs_le_abs_sub (ξ j x') (ξ j x)
    linarith
  · have hne : ∀ j, r ≠ ξ j x := fun j h => hr ((hfib x hx r).mpr ⟨j, h⟩)
    obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_fintype (fun j => |r - ξ j x| / 2)
      (fun j => by have := abs_pos.mpr (sub_ne_zero.mpr (hne j)); linarith)
    obtain ⟨η₁, hη₁, h₁⟩ := exists_box_of_continuousAt_fin hcont hδ
    refine ⟨min ηU (min η₁ δ), lt_min hηU (lt_min hη₁ hδ), fun x' hx' t ht htY => ?_⟩
    obtain ⟨j, rfl⟩ := (hfib x' (hboxU x' (hx'.mono (min_le_left _ _))) t).mp htY
    have h1 := h₁ x' (hx'.mono (le_trans (min_le_right _ _) (min_le_left _ _))) j
    have h2 := near_iff.mp (ht.mono (le_trans (min_le_right _ _) (min_le_right _ _)))
    have h3 := hδle j
    have h4 : |r - ξ j x| ≤ |ξ j x' - r| + |ξ j x' - ξ j x| := by
      calc |r - ξ j x| = |(ξ j x' - ξ j x) - (ξ j x' - r)| := by ring_nf
        _ ≤ |ξ j x' - ξ j x| + |ξ j x' - r| := abs_sub _ _
        _ = |ξ j x' - r| + |ξ j x' - ξ j x| := add_comm _ _
    linarith
  · obtain ⟨i, rfl⟩ := (hfib x hx r).mp hr
    obtain ⟨ε₀, hε₀, hε₀le⟩ := exists_pos_le_fintype
      (fun j => if j = i then 1 else |ξ j x - ξ i x| / 2)
      (fun j => by
        by_cases hj : j = i
        · simp only [hj, ite_true, one_pos]
        · simp only [hj, ite_false]
          have := abs_pos.mpr (sub_ne_zero.mpr (fun h => hj (hinj h)))
          linarith)
    refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
    obtain ⟨η₁, hη₁, h₁⟩ := exists_box_of_continuousAt_fin hcont hε
    refine ⟨min ηU η₁, lt_min hηU hη₁, fun x' hx' => ?_⟩
    have hx'U := hboxU x' (hx'.mono (min_le_left _ _))
    have hclose := h₁ x' (hx'.mono (min_le_right _ _))
    refine ⟨ξ i x', near_iff.mpr (hclose i), (hfib x' hx'U _).mpr ⟨i, rfl⟩, ?_⟩
    intro t' ht' ht'Y
    obtain ⟨j, rfl⟩ := (hfib x' hx'U t').mp ht'Y
    by_contra hji
    have hj : j ≠ i := fun h => hji (by rw [h])
    have h1 := hε₀le j
    simp only [hj, ite_false] at h1
    have h2 := near_iff.mp ht'
    have h3 := hclose j
    have h4 : |ξ j x - ξ i x| ≤ |ξ j x' - ξ i x| + |ξ j x' - ξ j x| := by
      calc |ξ j x - ξ i x| = |(ξ j x' - ξ i x) - (ξ j x' - ξ j x)| := by ring_nf
        _ ≤ |ξ j x' - ξ i x| + |ξ j x' - ξ j x| := abs_sub _ _
    linarith

/-- At a good point with finite fiber, the number of fiber points is locally constant. -/
theorem exists_box_ncard_eq_of_goodPt {d : ℕ} {Y : Set (Space (d + 1))} {x : Space d}
    (hgood : GoodPt Y x) (hfin : (fiber Y x).Finite) :
    ∃ η : ℝ, 0 < η ∧ ∀ x', InBox x x' η → (fiber Y x').ncard = (fiber Y x).ncard := by
  classical
  obtain ⟨⟨R, hR, ηB, hηB, hbound⟩, hnormal⟩ := hgood
  set S := fiber Y x
  let k := S.ncard
  let e := enumFin S hfin
  have he (j : Fin k) : e j ∈ S := enumFin_mem S hfin j
  have hsingle (j : Fin k) := (hnormal (e j)).2 (he j)
  choose ε₀ hε₀ hsing using hsingle
  obtain ⟨ε₁, hε₁, hε₁le⟩ := exists_pos_le_fintype ε₀ hε₀
  obtain ⟨ε₂, hε₂, hε₂le⟩ := exists_pos_le_fintype
    (fun p : Fin k × Fin k => if p.1 = p.2 then 1 else |e p.1 - e p.2| / 3)
    (fun p => by
      by_cases hp : p.1 = p.2
      · simp only [hp, ite_true, one_pos]
      · simp only [hp, ite_false]
        have := abs_pos.mpr (sub_ne_zero.mpr (fun h => hp (e.injective h)))
        linarith)
  set ε := min ε₁ ε₂ with hεdef
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hgap (j j' : Fin k) (hjj : j ≠ j') : 3 * ε ≤ |e j - e j'| := by
    have := hε₂le (j, j')
    simp only [hjj, ite_false] at this
    have : ε ≤ ε₂ := min_le_right _ _
    linarith
  have hsing' (j : Fin k) := hsing j ε hε (le_trans (min_le_left _ _) (hε₁le j))
  choose ηj hηj hηjspec using hsing'
  -- the compact rest of the window
  let W : Set ℝ := ⋃ j : Fin k, Ioo (e j - ε) (e j + ε)
  let K' : Set ℝ := Icc (-R) R \ W
  have hK' : IsCompact K' := isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_Ioo)
  have hKS (r : ℝ) (hr : r ∈ K') : r ∉ S := by
    intro hrS
    obtain ⟨j, rfl⟩ : ∃ j, e j = r := by
      rw [← range_enumFin S hfin] at hrS
      exact hrS
    exact hr.2 (mem_iUnion.mpr ⟨j, by constructor <;> linarith⟩)
  have hempty (r : K') := (hnormal r.1).1 (hKS r.1 r.2)
  choose ηr hηr hηrspec using hempty
  obtain ⟨T, hT⟩ := hK'.elim_finite_subcover (fun r : K' => Ioo (r.1 - ηr r) (r.1 + ηr r))
    (fun _ => isOpen_Ioo) (fun r hr => mem_iUnion.mpr ⟨⟨r, hr⟩, by
      have := hηr ⟨r, hr⟩
      constructor <;> linarith⟩)
  obtain ⟨ηT, hηT, hηTle⟩ := exists_pos_le_fintype (fun r : T => ηr r.1) (fun r => hηr r.1)
  obtain ⟨ηJ, hηJ, hηJle⟩ := exists_pos_le_fintype ηj hηj
  refine ⟨min ηB (min ηJ ηT), lt_min hηB (lt_min hηJ hηT), fun x' hx' => ?_⟩
  have hxB := hx'.mono (min_le_left _ _)
  have hxJ := hx'.mono (le_trans (min_le_right _ _) (min_le_left _ _))
  have hxT := hx'.mono (le_trans (min_le_right _ _) (min_le_right _ _))
  have hpts (j : Fin k) := hηjspec j x' (hxJ.mono (hηJle j))
  choose t ht hty htuniq using hpts
  have hinj : Function.Injective t := by
    intro j j' hjj
    by_contra hne
    have h1 := near_iff.mp (ht j)
    have h2 := near_iff.mp (ht j')
    have h3 := hgap j j' hne
    rw [hjj] at h1
    have h4 : |e j - e j'| ≤ |t j' - e j| + |t j' - e j'| := by
      calc |e j - e j'| = |(t j' - e j') - (t j' - e j)| := by ring_nf
        _ ≤ |t j' - e j'| + |t j' - e j| := abs_sub _ _
        _ = |t j' - e j| + |t j' - e j'| := add_comm _ _
    linarith
  have hrange : range t = fiber Y x' := by
    ext s
    constructor
    · rintro ⟨j, rfl⟩
      exact hty j
    · intro hs
      have hsR := near_iff.mp (hbound x' hxB s hs)
      rw [sub_zero] at hsR
      by_cases hsW : s ∈ W
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hsW
        refine ⟨j, (htuniq j s ⟨by linarith [hj.2], by linarith [hj.1]⟩ hs).symm⟩
      · exfalso
        have hsK : s ∈ K' := ⟨⟨by linarith [abs_lt.mp hsR], by linarith [abs_lt.mp hsR]⟩, hsW⟩
        obtain ⟨r, hrT, hsr⟩ := mem_iUnion₂.mp (hT hsK)
        exact hηrspec r x' (hxT.mono (hηTle ⟨r, hrT⟩)) s
          ⟨by linarith [hsr.2], by linarith [hsr.1]⟩ hs
  rw [← hrange, ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

end Hilbert16.SetCells.OMinimal
