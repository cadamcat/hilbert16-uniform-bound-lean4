import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
/-! # Reindexing, transitivity and local congruence of cut-ball comparisons

Comparisons on cut power balls pass along a reindexing of the anchors
that tends to infinity, compose transitively, and pass to families that
agree near every point of the balls. A fixed smooth map has bounded jets
near convergent anchors. Source: `05-elimination.tex:264–293,319–332,
425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}

namespace NearIn

/-- A comparison holds along any reindexing that tends to infinity. -/
theorem reindex {order A : ℕ} {f g : ℕ → Space N → ℝ} (h : NearIn a ρ power slice order A f g)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    NearIn (a ∘ s) (ρ ∘ s) power (slice ∘ s) order A (f ∘ s) (g ∘ s) := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  exact ⟨c, K, hc, hK, hs.eventually ev⟩

/-- Comparisons compose. -/
theorem trans {order A : ℕ} {f g k : ℕ → Space N → ℝ}
    (h₁ : NearIn a ρ power slice order A f g) (h₂ : NearIn a ρ power slice order A g k)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) : NearIn a ρ power slice order A f k := by
  obtain ⟨c₁, K₁, hc₁, hK₁, ev₁⟩ := h₁
  obtain ⟨c₂, K₂, hc₂, hK₂, ev₂⟩ := h₂
  refine ⟨min c₁ c₂, K₁ + K₂, lt_min hc₁ hc₂, add_pos hK₁ hK₂, ?_⟩
  filter_upwards [ev₁, ev₂, nonneg] with i e₁ e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  obtain ⟨sf, sg, d₁⟩ := e₁ x (mem_region_of_le scale (min_le_left _ _) hx)
  obtain ⟨-, sk, d₂⟩ := e₂ x (mem_region_of_le scale (min_le_right _ _) hx)
  refine ⟨sf, sk, fun j hj => ?_⟩
  have split : (fun z => f i z - k i z) =
      (fun z => f i z - g i z) + (fun z => g i z - k i z) := by
    funext z
    simp only [Pi.add_apply]
    ring
  have s₁ : ContDiffAt ℝ j (fun z => f i z - g i z) x := (sf.sub sg).of_le (by exact_mod_cast hj)
  have s₂ : ContDiffAt ℝ j (fun z => g i z - k i z) x := (sg.sub sk).of_le (by exact_mod_cast hj)
  rw [split, iteratedFDeriv_add_apply s₁ s₂, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (d₁ j hj) (d₂ j hj))

/-- Comparisons pass to families that agree near every point of the cut
balls. -/
theorem congr {order A : ℕ} {f g f' g' : ℕ → Space N → ℝ}
    (h : NearIn a ρ power slice order A f g)
    (same : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
      f i =ᶠ[𝓝 x] f' i ∧ g i =ᶠ[𝓝 x] g' i)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) : NearIn a ρ power slice order A f' g' := by
  obtain ⟨c₁, K, hc₁, hK, ev⟩ := h
  obtain ⟨c₂, hc₂, ev₂⟩ := same
  refine ⟨min c₁ c₂, K, lt_min hc₁ hc₂, hK, ?_⟩
  filter_upwards [ev, ev₂, nonneg] with i e e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  obtain ⟨sf, sg, d⟩ := e x (mem_region_of_le scale (min_le_left _ _) hx)
  obtain ⟨ef, eg⟩ := e₂ x (mem_region_of_le scale (min_le_right _ _) hx)
  refine ⟨sf.congr_of_eventuallyEq ef.symm, sg.congr_of_eventuallyEq eg.symm, fun j hj => ?_⟩
  have diff : (fun z => f' i z - g' i z) =ᶠ[𝓝 x] fun z => f i z - g i z := by
    filter_upwards [ef, eg] with z hf hg
    rw [hf, hg]
  rw [(diff.iteratedFDeriv ℝ j).self_of_nhds]
  exact d j hj

end NearIn

namespace GrowIn

/-- Growth holds along any reindexing that tends to infinity. -/
theorem reindex {order B : ℕ} {f : ℕ → Space N → ℝ} (h : GrowIn a ρ power slice order B f)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    GrowIn (a ∘ s) (ρ ∘ s) power (slice ∘ s) order B (f ∘ s) := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  exact ⟨c, K, hc, hK, hs.eventually ev⟩

/-- Growth passes to families that agree near every point of the cut
balls. -/
theorem congr {order B : ℕ} {f f' : ℕ → Space N → ℝ} (h : GrowIn a ρ power slice order B f)
    (same : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i, f i =ᶠ[𝓝 x] f' i)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) : GrowIn a ρ power slice order B f' := by
  obtain ⟨c₁, K, hc₁, hK, ev⟩ := h
  obtain ⟨c₂, hc₂, ev₂⟩ := same
  refine ⟨min c₁ c₂, K, lt_min hc₁ hc₂, hK, ?_⟩
  filter_upwards [ev, ev₂, nonneg] with i e e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  obtain ⟨sf, d⟩ := e x (mem_region_of_le scale (min_le_left _ _) hx)
  have ef := e₂ x (mem_region_of_le scale (min_le_right _ _) hx)
  refine ⟨sf.congr_of_eventuallyEq ef.symm, fun j hj => ?_⟩
  rw [← (ef.iteratedFDeriv ℝ j).self_of_nhds]
  exact d j hj

/-- A fixed smooth map has bounded jets on the cut balls about
convergent anchors. -/
theorem of_contDiff {order : ℕ} {f : Space N → ℝ} (hf : ContDiff ℝ order f) {a₀ : Space N}
    (conv : Tendsto a atTop (𝓝 a₀)) (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order 0 (fun _ => f) := by
  have compact : IsCompact (closedBall a₀ 2) := isCompact_closedBall a₀ 2
  have each : ∀ j : Fin (order + 1), ∃ D : ℝ, ∀ x ∈ closedBall a₀ 2,
      ‖iteratedFDeriv ℝ j f x‖ ≤ D := by
    intro j
    have hj : (j : ℕ) ≤ order := Nat.lt_succ_iff.mp j.isLt
    have cont : Continuous (iteratedFDeriv ℝ j f) :=
      hf.continuous_iteratedFDeriv (by exact_mod_cast hj)
    exact compact.exists_bound_of_continuousOn cont.continuousOn
  choose D hD using each
  refine ⟨1, 1 + ∑ j, |D j|, one_pos, by positivity, ?_⟩
  have near := (Metric.tendsto_nhds.mp conv) 1 one_pos
  filter_upwards [near, unit] with i hi hu x hx
  have inside : x ∈ closedBall a₀ 2 := by
    have hball : dist x (a i) < 1 * ρ i ^ power := hx.1
    have small : 1 * ρ i ^ power ≤ 1 := by
      rw [one_mul]
      exact pow_le_one₀ hu.1 hu.2
    rw [mem_closedBall]
    calc dist x a₀ ≤ dist x (a i) + dist (a i) a₀ := dist_triangle _ _ _
      _ ≤ 1 + 1 := add_le_add (lt_of_lt_of_le hball small).le hi.le
      _ = 2 := by norm_num
  refine ⟨hf.contDiffAt, fun j hj => ?_⟩
  rw [pow_zero, mul_one]
  have bound := hD ⟨j, Nat.lt_succ_of_le hj⟩ x inside
  have le : D ⟨j, Nat.lt_succ_of_le hj⟩ ≤ 1 + ∑ j, |D j| := by
    have := Finset.single_le_sum (f := fun j => |D j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ ⟨j, Nat.lt_succ_of_le hj⟩)
    have := le_abs_self (D ⟨j, Nat.lt_succ_of_le hj⟩)
    linarith
  exact bound.trans le

end GrowIn

/-- Maps of cut balls pass along any reindexing that tends to infinity. -/
theorem MapsRegions.reindex {a' : ℕ → Space M} {power' : ℕ} {slice' : ℕ → Set (Space M)}
    {Φ : ℕ → Space N → Space M}
    (h : MapsRegions a ρ power slice a' power' slice' Φ) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    MapsRegions (a ∘ s) (ρ ∘ s) power (slice ∘ s) (a' ∘ s) power' (slice' ∘ s) (Φ ∘ s) := by
  intro c' hc'
  obtain ⟨c, hc, ev⟩ := h c' hc'
  exact ⟨c, hc, hs.eventually ev⟩

#print axioms NearIn.reindex
#print axioms NearIn.trans
#print axioms NearIn.congr
#print axioms GrowIn.reindex
#print axioms GrowIn.congr
#print axioms GrowIn.of_contDiff
#print axioms MapsRegions.reindex

end Hilbert16.CleanRoom
