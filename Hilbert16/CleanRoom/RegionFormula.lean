import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegionCalculus
/-! # Packet formulas evaluated on two close families, on cut power balls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {count n m k : ℕ}

variable (a : ℕ → Space (n + k)) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space (n + k)))
  (base' : ℕ → Fin count → Space (n + k) → ℝ) (scale' : ℕ → Space (n + k) → Space m)

/-- Every analytic operation is holomorphic on an open domain, and its
arguments, evaluated on the second family, stay on the power balls in the
half of a real ball inside that domain.
Source: `05-elimination.tex:319–332` ("their analytic arguments remain in
a smaller common neighborhood of their regular limits"). -/
def InsideIn : PacketFormula count n m k → Prop
  | .base _ => True
  | .ordinary _ => True
  | .const _ => True
  | .monomial _ => True
  | .add f g => InsideIn f ∧ InsideIn g
  | .mul f g => InsideIn f ∧ InsideIn g
  | .deriv _ f => InsideIn f
  | .freeDeriv _ f => InsideIn f
  | .analytic s G U args => (∀ l, InsideIn (args l)) ∧ IsOpen U ∧ AnalyticOnNhd ℂ G U ∧
      ∃ (w : Space s) (r : ℝ), 0 < r ∧ closedBall w r ⊆ realPoints U ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
          (fun l => eval (base' i) (scale' i) (args l) x) ∈ ball w (r / 2)

variable (B : ℕ) (base : ℕ → Fin count → Space (n + k) → ℝ) (scale : ℕ → Space (n + k) → Space m)

/-- The leaves of the comparison: the base slots and the listed monomials
are compared to accuracy `A` and grow with loss `B`, through `order`. -/
def LeavesIn (order A : ℕ) (S : Set (Space m)) : Prop :=
  (∀ l, NearIn a ρ power slice order A (fun i => base i l) (fun i => base' i l) ∧
    GrowIn a ρ power slice order B (fun i => base' i l)) ∧
  ∀ γ ∈ S,
    NearIn a ρ power slice order A (fun i => eval (base i) (scale i) (.monomial γ))
      (fun i => eval (base' i) (scale' i) (.monomial γ)) ∧
    GrowIn a ρ power slice order B (fun i => eval (base' i) (scale' i) (.monomial γ))

variable {a ρ power slice base' scale' B base scale}

theorem LeavesIn.mono {order order' A : ℕ} {S S' : Set (Space m)}
    (h : LeavesIn a ρ power slice base' scale' B base scale order A S) (ho : order' ≤ order) (hS : S' ⊆ S)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    LeavesIn a ρ power slice base' scale' B base scale order' A S' :=
  ⟨fun l => ⟨(h.1 l).1.of_le ho le_rfl unit, (h.1 l).2.of_le ho le_rfl unit⟩,
    fun γ hγ => ⟨(h.2 γ (hS hγ)).1.of_le ho le_rfl unit, (h.2 γ (hS hγ)).2.of_le ho le_rfl unit⟩⟩

/-- A fixed packet formula evaluated on two families of slots and scales
that are close on the power balls is close there, with a loss fixed by
the formula and the requested order, and grows with a fixed loss.
Source: `05-elimination.tex:264–293,319–332`. -/
theorem near_eval_in (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (ordinary : ∀ (order : ℕ) (j : Fin n),
      GrowIn a ρ power slice order B (fun _ x => x (Fin.castAdd k j)))
    (f : PacketFormula count n m k) (inside : InsideIn a ρ power slice base' scale' f) (order : ℕ) :
    ∃ order' cost loss : ℕ, ∀ A, cost ≤ A →
      LeavesIn a ρ power slice base' scale' B base scale order' A f.Monomials →
      NearIn a ρ power slice order (A - cost) (fun i => eval (base i) (scale i) f)
        (fun i => eval (base' i) (scale' i) f) ∧
      GrowIn a ρ power slice order loss (fun i => eval (base' i) (scale' i) f) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  have pos : ∀ᶠ i in atTop, 0 < ρ i := unit.mono fun _ h => h.1
  induction f generalizing order with
  | base l =>
    refine ⟨order, 0, B, fun A _ h => ?_⟩
    rw [Nat.sub_zero]
    exact h.1 l
  | ordinary j =>
    exact ⟨order, 0, B, fun A _ _ =>
      ⟨NearIn.refl (fun _ x => contDiffAt_apply ℝ ℝ (Fin.castAdd k j) x) nonneg, ordinary order j⟩⟩
  | const c =>
    exact ⟨order, 0, B, fun A _ _ =>
      ⟨NearIn.refl (fun _ _ => contDiffAt_const) nonneg, GrowIn.const c unit⟩⟩
  | monomial γ =>
    refine ⟨order, 0, B, fun A _ h => ?_⟩
    rw [Nat.sub_zero]
    exact h.2 γ (by simp [Monomials])
  | add f g ihf ihg =>
    simp only [InsideIn] at inside
    obtain ⟨o₁, c₁, l₁, H₁⟩ := ihf inside.1 order
    obtain ⟨o₂, c₂, l₂, H₂⟩ := ihg inside.2 order
    refine ⟨max o₁ o₂, max c₁ c₂, max l₁ l₂, fun A hA h => ?_⟩
    obtain ⟨n₁, g₁⟩ := H₁ A ((le_max_left _ _).trans hA)
      (h.mono (le_max_left _ _) (fun γ hγ => Or.inl hγ) unit)
    obtain ⟨n₂, g₂⟩ := H₂ A ((le_max_right _ _).trans hA)
      (h.mono (le_max_right _ _) (fun γ hγ => Or.inr hγ) unit)
    exact ⟨NearIn.add (n₁.of_le le_rfl (Nat.sub_le_sub_left (le_max_left _ _) A) unit)
        (n₂.of_le le_rfl (Nat.sub_le_sub_left (le_max_right _ _) A) unit) nonneg,
      GrowIn.add (g₁.of_le le_rfl (le_max_left _ _) unit)
        (g₂.of_le le_rfl (le_max_right _ _) unit) nonneg⟩
  | mul f g ihf ihg =>
    simp only [InsideIn] at inside
    obtain ⟨o₁, c₁, l₁, H₁⟩ := ihf inside.1 order
    obtain ⟨o₂, c₂, l₂, H₂⟩ := ihg inside.2 order
    refine ⟨max o₁ o₂, max c₁ c₂ + max l₁ l₂, l₁ + l₂, fun A hA h => ?_⟩
    have hc : max c₁ c₂ ≤ A := (Nat.le_add_right _ _).trans hA
    obtain ⟨n₁, g₁⟩ := H₁ A ((le_max_left _ _).trans hc)
      (h.mono (le_max_left _ _) (fun γ hγ => Or.inl hγ) unit)
    obtain ⟨n₂, g₂⟩ := H₂ A ((le_max_right _ _).trans hc)
      (h.mono (le_max_right _ _) (fun γ hγ => Or.inr hγ) unit)
    have m₁ := n₁.of_le le_rfl (Nat.sub_le_sub_left (le_max_left c₁ c₂) A) unit
    have m₂ := n₂.of_le le_rfl (Nat.sub_le_sub_left (le_max_right c₁ c₂) A) unit
    have G₁ := g₁.of_le le_rfl (le_max_left l₁ l₂) unit
    have G₂ := g₂.of_le le_rfl (le_max_right l₁ l₂) unit
    have le : max l₁ l₂ ≤ A - max c₁ c₂ := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hA)
    have prod := NearIn.mul m₁ m₂ (m₂.growIn G₂ unit') G₁ le pos
    rw [Nat.sub_sub] at prod
    exact ⟨prod, GrowIn.mul g₁ g₂ nonneg⟩
  | deriv j f ih =>
    obtain ⟨o, c, l, H⟩ := ih inside (order + 1)
    refine ⟨o, c, l, fun A hA h => ?_⟩
    obtain ⟨hn, hg⟩ := H A hA h
    exact ⟨hn.deriv _ nonneg, hg.deriv _ nonneg⟩
  | freeDeriv j f ih =>
    obtain ⟨o, c, l, H⟩ := ih inside (order + 1)
    refine ⟨o, c, l, fun A hA h => ?_⟩
    obtain ⟨hn, hg⟩ := H A hA h
    exact ⟨hn.deriv _ nonneg, hg.deriv _ nonneg⟩
  | analytic s G U args ih =>
    simp only [InsideIn] at inside
    obtain ⟨hargs, hU, hG, w, r, hr, hsub, half⟩ := inside
    choose o c lo H using fun l => ih l (hargs l) (order + 1)
    let O := Finset.univ.sup o
    let C := Finset.univ.sup c
    let L := Finset.univ.sup lo
    refine ⟨O, C + order * L + 1, order * L, fun A hA h => ?_⟩
    have hCA : C ≤ A := ((Nat.le_add_right C (order * L)).trans (Nat.le_succ _)).trans hA
    have key : order * L + 1 ≤ A - C :=
      Nat.le_sub_of_add_le (by rw [Nat.add_comm]; rw [← Nat.add_assoc]; exact hA)
    have each : ∀ l, NearIn a ρ power slice (order + 1) (A - C)
        (fun i => eval (base i) (scale i) (args l)) (fun i => eval (base' i) (scale' i) (args l)) ∧
        GrowIn a ρ power slice order L (fun i => eval (base' i) (scale' i) (args l)) := by
      intro l
      have hcl : c l ≤ C := Finset.le_sup (f := c) (Finset.mem_univ l)
      obtain ⟨hn, hg⟩ := H l A (hcl.trans hCA)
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

#print axioms LeavesIn.mono
#print axioms near_eval_in

end PacketFormula

end Hilbert16.CleanRoom
