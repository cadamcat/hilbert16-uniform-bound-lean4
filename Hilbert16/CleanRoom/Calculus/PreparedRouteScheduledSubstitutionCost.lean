import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionFormula
/-! # Replacing operands of a finite formula at a matched position -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {d n m k d' n' m' k' : ℕ}

/-- The new monomial operands can be formulas with a regular
unit and a monomial division. The derivative directions are the
retained independent directions of this position.
Source: `05-elimination.tex:264–281,295–317,452–461`. -/
def substitute (σ : Fin n → Fin n') (τ : Fin k → Fin k')
    (slots : Fin d → PacketFormula d' n' m' k') (powers : Space m → PacketFormula d' n' m' k') :
    PacketFormula d n m k → PacketFormula d' n' m' k'
  | .base i => slots i
  | .ordinary j => .ordinary (σ j)
  | .const c => .const c
  | .monomial γ => powers γ
  | .add f g => .add (substitute σ τ slots powers f) (substitute σ τ slots powers g)
  | .mul f g => .mul (substitute σ τ slots powers f) (substitute σ τ slots powers g)
  | .deriv j f => .deriv (σ j) (substitute σ τ slots powers f)
  | .freeDeriv j f => .freeDeriv (τ j) (substitute σ τ slots powers f)
  | .analytic s G U args => .analytic s G U fun l => substitute σ τ slots powers (args l)

def OperandBounds (a : ℕ → Space (n' + k')) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space (n' + k')))
    (base' : Fin d → Space (n' + k') → ℝ) (scale' : Space (n' + k') → Space m)
    (base : Fin d' → Space (n' + k') → ℝ) (scale : Space (n' + k') → Space m')
    (slots : Fin d → PacketFormula d' n' m' k') (powers : Space m → PacketFormula d' n' m' k')
    (B : ℕ → ℕ) (order A : ℕ) (S : Set (Space m)) : Prop :=
  ∀ j ≤ order, (∀ l,
    NearIn a ρ power slice j A (fun _ => eval base scale (slots l)) (fun _ => base' l) ∧
    GrowIn a ρ power slice j (B j) (fun _ => base' l)) ∧
    ∀ γ ∈ S, NearIn a ρ power slice j A (fun _ => eval base scale (powers γ))
      (fun _ => eval base' scale' (.monomial γ)) ∧
      GrowIn a ρ power slice j (B j) (fun _ => eval base' scale' (.monomial γ))

theorem OperandBounds.mono {a : ℕ → Space (n' + k')} {ρ : ℕ → ℝ} {power : ℕ}
    {slice : ℕ → Set (Space (n' + k'))}
    {base' : Fin d → Space (n' + k') → ℝ} {scale' : Space (n' + k') → Space m}
    {base : Fin d' → Space (n' + k') → ℝ} {scale : Space (n' + k') → Space m'}
    {slots : Fin d → PacketFormula d' n' m' k'} {powers : Space m → PacketFormula d' n' m' k'}
    {B : ℕ → ℕ} {o o' A : ℕ} {S S' : Set (Space m)}
    (h : OperandBounds a ρ power slice base' scale' base scale slots powers B o A S)
    (le : o' ≤ o) (sub : S' ⊆ S) :
    OperandBounds a ρ power slice base' scale' base scale slots powers B o' A S' :=
  fun j hj => ⟨(h j (hj.trans le)).1, fun γ hγ => (h j (hj.trans le)).2 γ (sub hγ)⟩

/-- Each finite expression selects the order, accuracy loss and
growth loss before the receiving family is built. The cost of the
reciprocal operands may depend on the derivative order.
Source: `05-elimination.tex:264–281,295–332,452–461`. -/
theorem substitute_cost (B : ℕ → ℕ) (f : PacketFormula d n m k) :
    ∀ order : ℕ, ∃ order' cost loss : ℕ, ∀ {d' n' m' k' : ℕ}
      (σ : Fin n → Fin n') (τ : Fin k → Fin k')
      (slots : Fin d → PacketFormula d' n' m' k') (powers : Space m → PacketFormula d' n' m' k')
      (a : ℕ → Space (n' + k')) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space (n' + k')))
      (base' : Fin d → Space (n' + k') → ℝ) (scale' : Space (n' + k') → Space m)
      (base : Fin d' → Space (n' + k') → ℝ) (scale : Space (n' + k') → Space m'),
      Tendsto ρ atTop (𝓝 0) → (∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) →
      (∀ (j : ℕ) (l : Fin n'), GrowIn a ρ power slice j (B j) (fun _ x => x (Fin.castAdd k' l))) →
      InsideIn a ρ power slice (fun _ => base') (fun _ => scale') (f.map id σ τ id) →
      ∀ A, cost ≤ A → OperandBounds a ρ power slice base' scale' base scale slots powers B order' A f.Monomials →
        NearIn a ρ power slice order (A - cost) (fun _ => eval base scale (f.substitute σ τ slots powers))
          (fun _ => eval base' scale' (f.map id σ τ id)) ∧
        GrowIn a ρ power slice order loss (fun _ => eval base' scale' (f.map id σ τ id)) := by
  induction f with
  | base l =>
    intro order
    refine ⟨order, 0, B order, fun {_ _ _ _} σ τ slots powers a ρ power slice base' scale' base scale _ _ _ _ A _ h => ?_⟩
    rw [Nat.sub_zero]
    exact (h order le_rfl).1 l
  | ordinary j =>
    intro order
    exact ⟨order, 0, B order, fun {_ _ _ _} σ τ slots powers a ρ power slice base' scale' base scale _ unit ordinary _ A _ _ =>
      ⟨NearIn.refl (fun _ x => contDiffAt_apply ℝ ℝ (Fin.castAdd _ (σ j)) x)
        (unit.mono fun _ h => h.1.le), ordinary order (σ j)⟩⟩
  | const c =>
    intro order
    exact ⟨order, 0, B order, fun {_ _ _ _} σ τ slots powers a ρ power slice base' scale' base scale _ unit _ _ A _ _ =>
      ⟨NearIn.refl (fun _ _ => contDiffAt_const) (unit.mono fun _ h => h.1.le),
        GrowIn.const c unit⟩⟩
  | monomial γ =>
    intro order
    refine ⟨order, 0, B order, fun {_ _ _ _} σ τ slots powers a ρ power slice base' scale' base scale _ _ _ _ A _ h => ?_⟩
    rw [Nat.sub_zero]
    exact (h order le_rfl).2 γ (by simp [Monomials])
  | add f g ihf ihg =>
    intro order
    obtain ⟨o₁, c₁, l₁, H₁⟩ := ihf order
    obtain ⟨o₂, c₂, l₂, H₂⟩ := ihg order
    refine ⟨max o₁ o₂, max c₁ c₂, max l₁ l₂,
      fun {_ _ _ _} σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary inside A hA h => ?_⟩
    have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
    simp only [map, InsideIn] at inside
    obtain ⟨n₁, g₁⟩ := H₁ σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary inside.1 A
      ((le_max_left _ _).trans hA) (h.mono (le_max_left _ _) (fun γ hγ => Or.inl hγ))
    obtain ⟨n₂, g₂⟩ := H₂ σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary inside.2 A
      ((le_max_right _ _).trans hA) (h.mono (le_max_right _ _) (fun γ hγ => Or.inr hγ))
    exact ⟨NearIn.add (n₁.of_le le_rfl (Nat.sub_le_sub_left (le_max_left _ _) A) unit)
        (n₂.of_le le_rfl (Nat.sub_le_sub_left (le_max_right _ _) A) unit) nonneg,
      GrowIn.add (g₁.of_le le_rfl (le_max_left _ _) unit)
        (g₂.of_le le_rfl (le_max_right _ _) unit) nonneg⟩
  | mul f g ihf ihg =>
    intro order
    obtain ⟨o₁, c₁, l₁, H₁⟩ := ihf order
    obtain ⟨o₂, c₂, l₂, H₂⟩ := ihg order
    refine ⟨max o₁ o₂, max c₁ c₂ + max l₁ l₂, l₁ + l₂,
      fun {_ _ _ _} σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary inside A hA h => ?_⟩
    have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
    have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
    have pos : ∀ᶠ i in atTop, 0 < ρ i := unit.mono fun _ h => h.1
    simp only [map, InsideIn] at inside
    have hc : max c₁ c₂ ≤ A := (Nat.le_add_right _ _).trans hA
    obtain ⟨n₁, g₁⟩ := H₁ σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary inside.1 A
      ((le_max_left _ _).trans hc) (h.mono (le_max_left _ _) (fun γ hγ => Or.inl hγ))
    obtain ⟨n₂, g₂⟩ := H₂ σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary inside.2 A
      ((le_max_right _ _).trans hc) (h.mono (le_max_right _ _) (fun γ hγ => Or.inr hγ))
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
    refine ⟨o, c, l, fun {_ _ _ _} σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary inside A hA h => ?_⟩
    have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
    obtain ⟨hn, hg⟩ := H σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary inside A hA h
    exact ⟨hn.deriv _ nonneg, hg.deriv _ nonneg⟩
  | freeDeriv j f ih =>
    intro order
    obtain ⟨o, c, l, H⟩ := ih (order + 1)
    refine ⟨o, c, l, fun {_ _ _ _} σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary inside A hA h => ?_⟩
    have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
    obtain ⟨hn, hg⟩ := H σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary inside A hA h
    exact ⟨hn.deriv _ nonneg, hg.deriv _ nonneg⟩
  | analytic s G U args ih =>
    intro order
    choose o c lo H using fun l => ih l (order + 1)
    let O := Finset.univ.sup o
    let C := Finset.univ.sup c
    let L := Finset.univ.sup lo
    refine ⟨O, C + order * L + 1, order * L,
      fun {_ _ _ _} σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary inside A hA h => ?_⟩
    simp only [map, InsideIn] at inside
    obtain ⟨hargs, hU, hG, w, r, hr, hsub, half⟩ := inside
    have hCA : C ≤ A := ((Nat.le_add_right C (order * L)).trans (Nat.le_succ _)).trans hA
    have key : order * L + 1 ≤ A - C :=
      Nat.le_sub_of_add_le (by rw [Nat.add_comm]; rw [← Nat.add_assoc]; exact hA)
    have each : ∀ l, NearIn a ρ power slice (order + 1) (A - C)
        (fun _ => eval base scale ((args l).substitute σ τ slots powers)) (fun _ => eval base' scale' ((args l).map id σ τ id)) ∧
        GrowIn a ρ power slice order L (fun _ => eval base' scale' ((args l).map id σ τ id)) := by
      intro l
      have hcl : c l ≤ C := Finset.le_sup (f := c) (Finset.mem_univ l)
      obtain ⟨hn, hg⟩ := H l σ τ slots powers a ρ power slice base' scale' base scale lim unit ordinary (hargs l) A
        (hcl.trans hCA)
        (h.mono (Finset.le_sup (f := o) (Finset.mem_univ l))
          (subset_iUnion (fun l => (args l).Monomials) l))
      exact ⟨hn.of_le le_rfl (Nat.sub_le_sub_left hcl A) unit,
        hg.of_le (Nat.le_succ order) (Finset.le_sup (f := lo) (Finset.mem_univ l)) unit⟩
    have both := NearIn.inside (F := fun _ x l => eval base scale ((args l).substitute σ τ slots powers) x)
      (F' := fun _ x l => eval base' scale' ((args l).map id σ τ id) x) (fun l => (each l).1)
      ((Nat.le_add_left 1 (order * L)).trans key) lim unit hr half
    have near := NearIn.comp (F := fun _ x l => eval base scale ((args l).substitute σ τ slots powers) x)
      (F' := fun _ x l => eval base' scale' ((args l).map id σ τ id) x)
      (realPoints_open hU) (contDiffOn_realPart hU hG (order + 2)) hsub
      (fun l => (each l).1) (fun l => (each l).2) both ((Nat.le_succ _).trans key) unit
    have grow := GrowIn.comp (F' := fun _ x l => eval base' scale' ((args l).map id σ τ id) x)
      (realPoints_open hU) (contDiffOn_realPart hU hG order) hsub (fun l => (each l).2)
      (by
        obtain ⟨c', hc', ev⟩ := half
        exact ⟨c', hc', ev.mono fun i hi x hx => ball_subset_ball (by linarith) (hi x hx)⟩)
      unit
    have acc : A - (C + order * L + 1) ≤ A - C - order * L := by
      rw [Nat.sub_sub]
      exact Nat.sub_le_sub_left (Nat.le_succ _) A
    exact ⟨near.of_le le_rfl acc unit, grow⟩

#print axioms OperandBounds.mono
#print axioms substitute_cost

end Hilbert16.CleanRoom.PacketFormula
