import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionFormula
/-! # Formula comparisons with costs fixed by the formula

The derivative order needed at the leaves, the loss of accuracy and the
growth loss of a formula comparison on cut power balls depend only on the
formula, the requested order and the growth of the leaves, not on the
families compared. So they can be fixed before the families are built.
Source: `05-elimination.tex:264–293,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {count n m k : ℕ}

/-- The comparison of a fixed formula, with its costs chosen before the
families. -/
theorem near_eval_uniform (B : ℕ) :
    ∀ (f : PacketFormula count n m k) (order : ℕ), ∃ order' cost loss : ℕ,
      ∀ (a : ℕ → Space (n + k)) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space (n + k)))
        (base' : ℕ → Fin count → Space (n + k) → ℝ) (scale' : ℕ → Space (n + k) → Space m)
        (base : ℕ → Fin count → Space (n + k) → ℝ) (scale : ℕ → Space (n + k) → Space m),
        Tendsto ρ atTop (𝓝 0) → (∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) →
        (∀ (order : ℕ) (j : Fin n), GrowIn a ρ power slice order B (fun _ x => x (Fin.castAdd k j))) →
        InsideIn a ρ power slice base' scale' f →
        ∀ A, cost ≤ A → LeavesIn a ρ power slice base' scale' B base scale order' A f.Monomials →
          NearIn a ρ power slice order (A - cost) (fun i => eval (base i) (scale i) f)
            (fun i => eval (base' i) (scale' i) f) ∧
          GrowIn a ρ power slice order loss (fun i => eval (base' i) (scale' i) f) := by
  intro f
  induction f with
  | base l =>
    intro order
    refine ⟨order, 0, B, fun a ρ power slice base' scale' base scale _ _ _ _ A _ h => ?_⟩
    rw [Nat.sub_zero]
    exact h.1 l
  | ordinary j =>
    intro order
    exact ⟨order, 0, B, fun a ρ power slice base' scale' base scale _ unit ordinary _ A _ _ =>
      ⟨NearIn.refl (fun _ x => contDiffAt_apply ℝ ℝ (Fin.castAdd k j) x)
        (unit.mono fun _ h => h.1.le), ordinary order j⟩⟩
  | const c =>
    intro order
    exact ⟨order, 0, B, fun a ρ power slice base' scale' base scale _ unit _ _ A _ _ =>
      ⟨NearIn.refl (fun _ _ => contDiffAt_const) (unit.mono fun _ h => h.1.le),
        GrowIn.const c unit⟩⟩
  | monomial γ =>
    intro order
    refine ⟨order, 0, B, fun a ρ power slice base' scale' base scale _ _ _ _ A _ h => ?_⟩
    rw [Nat.sub_zero]
    exact h.2 γ (by simp [Monomials])
  | add f g ihf ihg =>
    intro order
    obtain ⟨o₁, c₁, l₁, H₁⟩ := ihf order
    obtain ⟨o₂, c₂, l₂, H₂⟩ := ihg order
    refine ⟨max o₁ o₂, max c₁ c₂, max l₁ l₂,
      fun a ρ power slice base' scale' base scale lim unit ordinary inside A hA h => ?_⟩
    have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
    simp only [InsideIn] at inside
    obtain ⟨n₁, g₁⟩ := H₁ a ρ power slice base' scale' base scale lim unit ordinary inside.1 A
      ((le_max_left _ _).trans hA) (h.mono (le_max_left _ _) (fun γ hγ => Or.inl hγ) unit)
    obtain ⟨n₂, g₂⟩ := H₂ a ρ power slice base' scale' base scale lim unit ordinary inside.2 A
      ((le_max_right _ _).trans hA) (h.mono (le_max_right _ _) (fun γ hγ => Or.inr hγ) unit)
    exact ⟨NearIn.add (n₁.of_le le_rfl (Nat.sub_le_sub_left (le_max_left _ _) A) unit)
        (n₂.of_le le_rfl (Nat.sub_le_sub_left (le_max_right _ _) A) unit) nonneg,
      GrowIn.add (g₁.of_le le_rfl (le_max_left _ _) unit)
        (g₂.of_le le_rfl (le_max_right _ _) unit) nonneg⟩
  | mul f g ihf ihg =>
    intro order
    obtain ⟨o₁, c₁, l₁, H₁⟩ := ihf order
    obtain ⟨o₂, c₂, l₂, H₂⟩ := ihg order
    refine ⟨max o₁ o₂, max c₁ c₂ + max l₁ l₂, l₁ + l₂,
      fun a ρ power slice base' scale' base scale lim unit ordinary inside A hA h => ?_⟩
    have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
    have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
    have pos : ∀ᶠ i in atTop, 0 < ρ i := unit.mono fun _ h => h.1
    simp only [InsideIn] at inside
    have hc : max c₁ c₂ ≤ A := (Nat.le_add_right _ _).trans hA
    obtain ⟨n₁, g₁⟩ := H₁ a ρ power slice base' scale' base scale lim unit ordinary inside.1 A
      ((le_max_left _ _).trans hc) (h.mono (le_max_left _ _) (fun γ hγ => Or.inl hγ) unit)
    obtain ⟨n₂, g₂⟩ := H₂ a ρ power slice base' scale' base scale lim unit ordinary inside.2 A
      ((le_max_right _ _).trans hc) (h.mono (le_max_right _ _) (fun γ hγ => Or.inr hγ) unit)
    have m₁ := n₁.of_le le_rfl (Nat.sub_le_sub_left (le_max_left c₁ c₂) A) unit
    have m₂ := n₂.of_le le_rfl (Nat.sub_le_sub_left (le_max_right c₁ c₂) A) unit
    have G₁ := g₁.of_le le_rfl (le_max_left l₁ l₂) unit
    have G₂ := g₂.of_le le_rfl (le_max_right l₁ l₂) unit
    have le : max l₁ l₂ ≤ A - max c₁ c₂ := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hA)
    have prod := NearIn.mul m₁ m₂ (m₂.growIn G₂ unit') G₁ le pos
    rw [Nat.sub_sub] at prod
    exact ⟨prod, GrowIn.mul g₁ g₂ nonneg⟩
  | deriv j f ih =>
    intro order
    obtain ⟨o, c, l, H⟩ := ih (order + 1)
    refine ⟨o, c, l, fun a ρ power slice base' scale' base scale lim unit ordinary inside A hA h => ?_⟩
    have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
    obtain ⟨hn, hg⟩ := H a ρ power slice base' scale' base scale lim unit ordinary inside A hA h
    exact ⟨hn.deriv _ nonneg, hg.deriv _ nonneg⟩
  | freeDeriv j f ih =>
    intro order
    obtain ⟨o, c, l, H⟩ := ih (order + 1)
    refine ⟨o, c, l, fun a ρ power slice base' scale' base scale lim unit ordinary inside A hA h => ?_⟩
    have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
    obtain ⟨hn, hg⟩ := H a ρ power slice base' scale' base scale lim unit ordinary inside A hA h
    exact ⟨hn.deriv _ nonneg, hg.deriv _ nonneg⟩
  | analytic s G U args ih =>
    intro order
    choose o c lo H using fun l => ih l (order + 1)
    let O := Finset.univ.sup o
    let C := Finset.univ.sup c
    let L := Finset.univ.sup lo
    refine ⟨O, C + order * L + 1, order * L,
      fun a ρ power slice base' scale' base scale lim unit ordinary inside A hA h => ?_⟩
    simp only [InsideIn] at inside
    obtain ⟨hargs, hU, hG, w, r, hr, hsub, half⟩ := inside
    have hCA : C ≤ A := ((Nat.le_add_right C (order * L)).trans (Nat.le_succ _)).trans hA
    have key : order * L + 1 ≤ A - C :=
      Nat.le_sub_of_add_le (by rw [Nat.add_comm]; rw [← Nat.add_assoc]; exact hA)
    have each : ∀ l, NearIn a ρ power slice (order + 1) (A - C)
        (fun i => eval (base i) (scale i) (args l)) (fun i => eval (base' i) (scale' i) (args l)) ∧
        GrowIn a ρ power slice order L (fun i => eval (base' i) (scale' i) (args l)) := by
      intro l
      have hcl : c l ≤ C := Finset.le_sup (f := c) (Finset.mem_univ l)
      obtain ⟨hn, hg⟩ := H l a ρ power slice base' scale' base scale lim unit ordinary (hargs l) A
        (hcl.trans hCA)
        (h.mono (Finset.le_sup (f := o) (Finset.mem_univ l))
          (subset_iUnion (fun l => (args l).Monomials) l) unit)
      exact ⟨hn.of_le le_rfl (Nat.sub_le_sub_left hcl A) unit,
        hg.of_le (Nat.le_succ order) (Finset.le_sup (f := lo) (Finset.mem_univ l)) unit⟩
    have both := NearIn.inside (F := fun i x l => eval (base i) (scale i) (args l) x)
      (F' := fun i x l => eval (base' i) (scale' i) (args l) x) (fun l => (each l).1)
      ((Nat.le_add_left 1 (order * L)).trans key) lim unit hr half
    have near := NearIn.comp (F := fun i x l => eval (base i) (scale i) (args l) x)
      (F' := fun i x l => eval (base' i) (scale' i) (args l) x)
      (realPoints_open hU) (contDiffOn_realPart hU hG (order + 2)) hsub
      (fun l => (each l).1) (fun l => (each l).2) both ((Nat.le_succ _).trans key) unit
    have grow := GrowIn.comp (F' := fun i x l => eval (base' i) (scale' i) (args l) x)
      (realPoints_open hU) (contDiffOn_realPart hU hG order) hsub (fun l => (each l).2)
      (by
        obtain ⟨c', hc', ev⟩ := half
        exact ⟨c', hc', ev.mono fun i hi x hx => ball_subset_ball (by linarith) (hi x hx)⟩)
      unit
    have acc : A - (C + order * L + 1) ≤ A - C - order * L := by
      rw [Nat.sub_sub]
      exact Nat.sub_le_sub_left (Nat.le_succ _) A
    exact ⟨near.of_le le_rfl acc unit, grow⟩

end PacketFormula

#print axioms PacketFormula.near_eval_uniform

end Hilbert16.CleanRoom
