import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialSlots
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.StoreSlots
import Hilbert16.CleanRoom.StoreTransport
/-! # Comparison costs fixed by the operation tree

The derivative order needed at the leaves, the loss of accuracy and the
growth loss of a formula comparison depend only on the tree of
operations of the formula, not on its leaves nor on the coordinates it
reads. Re-indexing a formula, or reading its monomials from slots, keeps
the tree. So the costs of a lifted store are fixed by the center store
before the lifted chart, its slots and its common inputs are chosen.
Source: `05-elimination.tex:264–293,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The tree of operations of a formula, with its leaves forgotten. -/
inductive Skeleton where
  | leaf
  | add (f g : Skeleton)
  | mul (f g : Skeleton)
  | deriv (f : Skeleton)
  | analytic (s : ℕ) (args : Fin s → Skeleton)

namespace PacketFormula

variable {count count' n n' m m' k k' : ℕ}

/-- The tree of operations of a formula. -/
def skeleton : PacketFormula count n m k → Skeleton
  | .base _ => .leaf
  | .ordinary _ => .leaf
  | .const _ => .leaf
  | .monomial _ => .leaf
  | .add f g => .add (skeleton f) (skeleton g)
  | .mul f g => .mul (skeleton f) (skeleton g)
  | .deriv _ f => .deriv (skeleton f)
  | .freeDeriv _ f => .deriv (skeleton f)
  | .analytic s _ _ args => .analytic s fun l => skeleton (args l)

/-- Re-indexing keeps the tree of operations. -/
theorem skeleton_map (τ : Fin count → Fin count') (σ : Fin n → Fin n') (τF : Fin k → Fin k')
    (ρ : Space m → Space m') (f : PacketFormula count n m k) :
    (f.map τ σ τF ρ).skeleton = f.skeleton := by
  induction f with
  | base _ => rfl
  | ordinary _ => rfl
  | const _ => rfl
  | monomial _ => rfl
  | add f g ihf ihg => simp only [map, skeleton, ihf, ihg]
  | mul f g ihf ihg => simp only [map, skeleton, ihf, ihg]
  | deriv _ f ih => simp only [map, skeleton, ih]
  | freeDeriv _ f ih => simp only [map, skeleton, ih]
  | analytic s G U args ih => simp only [map, skeleton, ih]

/-- Reading the monomials from slots keeps the tree of operations. -/
theorem skeleton_slotMonomials (τ : Fin count → Fin count') (slot : Space m → Fin count')
    (f : PacketFormula count n m k) : (f.slotMonomials τ slot).skeleton = f.skeleton := by
  induction f with
  | base _ => rfl
  | ordinary _ => rfl
  | const _ => rfl
  | monomial _ => rfl
  | add f g ihf ihg => simp only [slotMonomials, skeleton, ihf, ihg]
  | mul f g ihf ihg => simp only [slotMonomials, skeleton, ihf, ihg]
  | deriv _ f ih => simp only [slotMonomials, skeleton, ih]
  | freeDeriv _ f ih => simp only [slotMonomials, skeleton, ih]
  | analytic s G U args ih => simp only [slotMonomials, skeleton, ih]

/-- The comparison of every formula with a given tree of operations,
with costs chosen before the formula. -/
theorem near_eval_skeleton (B : ℕ) :
    ∀ (S : Skeleton) (order : ℕ), ∃ order' cost loss : ℕ,
      ∀ {count n m k : ℕ} (f : PacketFormula count n m k), f.skeleton = S →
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
  intro S
  induction S with
  | leaf =>
    intro order
    refine ⟨order, 0, B, ?_⟩
    intro count n m k f hf
    cases f
    case base l =>
      intro a ρ power slice base' scale' base scale _ _ _ _ A _ h
      rw [Nat.sub_zero]
      exact h.1 l
    case ordinary j =>
      intro a ρ power slice base' scale' base scale _ unit ordinary _ A _ _
      exact ⟨NearIn.refl (fun _ x => contDiffAt_apply ℝ ℝ (Fin.castAdd k j) x)
        (unit.mono fun _ h => h.1.le), ordinary order j⟩
    case const c =>
      intro a ρ power slice base' scale' base scale _ unit _ _ A _ _
      exact ⟨NearIn.refl (fun _ _ => contDiffAt_const) (unit.mono fun _ h => h.1.le),
        GrowIn.const c unit⟩
    case monomial γ =>
      intro a ρ power slice base' scale' base scale _ _ _ _ A _ h
      rw [Nat.sub_zero]
      exact h.2 γ (by simp [Monomials])
    all_goals simp [skeleton] at hf
  | add S₁ S₂ ih₁ ih₂ =>
    intro order
    obtain ⟨o₁, c₁, l₁, H₁⟩ := ih₁ order
    obtain ⟨o₂, c₂, l₂, H₂⟩ := ih₂ order
    refine ⟨max o₁ o₂, max c₁ c₂, max l₁ l₂, ?_⟩
    intro count n m k f hf
    cases f
    case add f g =>
      simp only [skeleton, Skeleton.add.injEq] at hf
      intro a ρ power slice base' scale' base scale lim unit ordinary inside A hA h
      have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
      simp only [InsideIn] at inside
      obtain ⟨n₁, g₁⟩ := H₁ f hf.1 a ρ power slice base' scale' base scale lim unit ordinary
        inside.1 A ((le_max_left _ _).trans hA)
        (h.mono (le_max_left _ _) (fun γ hγ => Or.inl hγ) unit)
      obtain ⟨n₂, g₂⟩ := H₂ g hf.2 a ρ power slice base' scale' base scale lim unit ordinary
        inside.2 A ((le_max_right _ _).trans hA)
        (h.mono (le_max_right _ _) (fun γ hγ => Or.inr hγ) unit)
      exact ⟨NearIn.add (n₁.of_le le_rfl (Nat.sub_le_sub_left (le_max_left _ _) A) unit)
          (n₂.of_le le_rfl (Nat.sub_le_sub_left (le_max_right _ _) A) unit) nonneg,
        GrowIn.add (g₁.of_le le_rfl (le_max_left _ _) unit)
          (g₂.of_le le_rfl (le_max_right _ _) unit) nonneg⟩
    all_goals simp [skeleton] at hf
  | mul S₁ S₂ ih₁ ih₂ =>
    intro order
    obtain ⟨o₁, c₁, l₁, H₁⟩ := ih₁ order
    obtain ⟨o₂, c₂, l₂, H₂⟩ := ih₂ order
    refine ⟨max o₁ o₂, max c₁ c₂ + max l₁ l₂, l₁ + l₂, ?_⟩
    intro count n m k f hf
    cases f
    case mul f g =>
      simp only [skeleton, Skeleton.mul.injEq] at hf
      intro a ρ power slice base' scale' base scale lim unit ordinary inside A hA h
      have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
      have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
      have pos : ∀ᶠ i in atTop, 0 < ρ i := unit.mono fun _ h => h.1
      simp only [InsideIn] at inside
      have hc : max c₁ c₂ ≤ A := (Nat.le_add_right _ _).trans hA
      obtain ⟨n₁, g₁⟩ := H₁ f hf.1 a ρ power slice base' scale' base scale lim unit ordinary
        inside.1 A ((le_max_left _ _).trans hc)
        (h.mono (le_max_left _ _) (fun γ hγ => Or.inl hγ) unit)
      obtain ⟨n₂, g₂⟩ := H₂ g hf.2 a ρ power slice base' scale' base scale lim unit ordinary
        inside.2 A ((le_max_right _ _).trans hc)
        (h.mono (le_max_right _ _) (fun γ hγ => Or.inr hγ) unit)
      have m₁ := n₁.of_le le_rfl (Nat.sub_le_sub_left (le_max_left c₁ c₂) A) unit
      have m₂ := n₂.of_le le_rfl (Nat.sub_le_sub_left (le_max_right c₁ c₂) A) unit
      have G₁ := g₁.of_le le_rfl (le_max_left l₁ l₂) unit
      have G₂ := g₂.of_le le_rfl (le_max_right l₁ l₂) unit
      have le : max l₁ l₂ ≤ A - max c₁ c₂ :=
        Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hA)
      have prod := NearIn.mul m₁ m₂ (m₂.growIn G₂ unit') G₁ le pos
      rw [Nat.sub_sub] at prod
      exact ⟨prod, GrowIn.mul g₁ g₂ nonneg⟩
    all_goals simp [skeleton] at hf
  | deriv S ih =>
    intro order
    obtain ⟨o, c, l, H⟩ := ih (order + 1)
    refine ⟨o, c, l, ?_⟩
    intro count n m k f hf
    cases f
    case deriv j f =>
      simp only [skeleton, Skeleton.deriv.injEq] at hf
      intro a ρ power slice base' scale' base scale lim unit ordinary inside A hA h
      have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
      obtain ⟨hn, hg⟩ := H f hf a ρ power slice base' scale' base scale lim unit ordinary inside
        A hA h
      exact ⟨hn.deriv _ nonneg, hg.deriv _ nonneg⟩
    case freeDeriv j f =>
      simp only [skeleton, Skeleton.deriv.injEq] at hf
      intro a ρ power slice base' scale' base scale lim unit ordinary inside A hA h
      have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
      obtain ⟨hn, hg⟩ := H f hf a ρ power slice base' scale' base scale lim unit ordinary inside
        A hA h
      exact ⟨hn.deriv _ nonneg, hg.deriv _ nonneg⟩
    all_goals simp [skeleton] at hf
  | analytic s Sargs ih =>
    intro order
    choose o c lo H using fun l => ih l (order + 1)
    let O := Finset.univ.sup o
    let C := Finset.univ.sup c
    let L := Finset.univ.sup lo
    refine ⟨O, C + order * L + 1, order * L, ?_⟩
    intro count n m k f hf
    cases f
    case analytic s' G U args =>
      simp only [skeleton, Skeleton.analytic.injEq] at hf
      obtain ⟨rfl, hargs'⟩ := hf
      have hsk : ∀ l, (args l).skeleton = Sargs l := fun l => congrFun (eq_of_heq hargs') l
      intro a ρ power slice base' scale' base scale lim unit ordinary inside A hA h
      simp only [InsideIn] at inside
      obtain ⟨hargs, hU, hG, w, r, hr, hsub, half⟩ := inside
      have hCA : C ≤ A := ((Nat.le_add_right C (order * L)).trans (Nat.le_succ _)).trans hA
      have key : order * L + 1 ≤ A - C :=
        Nat.le_sub_of_add_le (by rw [Nat.add_comm]; rw [← Nat.add_assoc]; exact hA)
      have each : ∀ l, NearIn a ρ power slice (order + 1) (A - C)
          (fun i => eval (base i) (scale i) (args l))
            (fun i => eval (base' i) (scale' i) (args l)) ∧
          GrowIn a ρ power slice order L (fun i => eval (base' i) (scale' i) (args l)) := by
        intro l
        have hcl : c l ≤ C := Finset.le_sup (f := c) (Finset.mem_univ l)
        obtain ⟨hn, hg⟩ := H l (args l) (hsk l) a ρ power slice base' scale' base scale lim unit
          ordinary (hargs l) A (hcl.trans hCA)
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
    all_goals simp [skeleton] at hf

variable {count'' : ℕ}

/-- The comparison of a lifted store that reads its monomials from
slots, with costs fixed by the tree of operations of the center store
and the requested order, before the selection and the slots. -/
theorem near_eval_slotted_skeleton (B : ℕ) (S : Skeleton) (order : ℕ) :
    ∃ order' cost loss : ℕ,
      ∀ {count count' count'' n n' m k k' : ℕ} {σ : Fin n → Fin n'} {τF : Fin k → Fin k'},
      Function.Injective σ → Function.Injective τF →
      ∀ (ι : Fin count → Fin count') (slot : Space m → Fin count') (τ : Fin count' → Fin count'')
        (f : PacketFormula count n m k), f.skeleton = S →
      ∀ (a : ℕ → Space (n' + k')) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space (n' + k')))
        (baseU : ℕ → Fin count → Space (n + k) → ℝ) (scaleU : ℕ → Space (n + k) → Space m)
        (slotU : ℕ → Fin count' → Space (n + k) → ℝ)
        (baseW : ℕ → Fin count'' → Space (n' + k') → ℝ) (scaleW : ℕ → Space (n' + k') → Space m),
        (∀ i l, slotU i (ι l) = baseU i l) →
        (∀ i, ∀ γ ∈ f.Monomials,
          slotU i (slot γ) = fun x => Real.exp (-(∑ j, γ j * scaleU i x j))) →
        Tendsto ρ atTop (𝓝 0) → (∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) →
        (∀ (order : ℕ) (j : Fin n'),
          GrowIn a ρ power slice order B (fun _ x => x (Fin.castAdd k' j))) →
        InsideIn a ρ power slice (fun i l => baseU i l ∘ select σ τF)
          (fun i => scaleU i ∘ select σ τF) (f.map id σ τF id) →
        ∀ A, cost ≤ A →
          (∀ l, NearIn a ρ power slice order' A (fun i => baseW i (τ l))
              (fun i => slotU i l ∘ select σ τF) ∧
            GrowIn a ρ power slice order' B (fun i => slotU i l ∘ select σ τF)) →
          NearIn a ρ power slice order (A - cost)
            (fun i => eval (baseW i) (scaleW i) ((f.slotMonomials ι slot).map τ σ τF id))
            (fun i => eval (baseU i) (scaleU i) f ∘ select σ τF) ∧
          GrowIn a ρ power slice order loss
            (fun i => eval (baseU i) (scaleU i) f ∘ select σ τF) := by
  obtain ⟨order', cost, loss, H⟩ := near_eval_skeleton B S order
  refine ⟨order', cost, loss, ?_⟩
  intro count count' count'' n n' m k k' σ τF hσ hτ ι slot τ f hf a ρ power slice baseU scaleU
    slotU baseW scaleW hb hm lim unit ordinary inside A hA leaves
  let f₁ := f.slotMonomials ι slot
  have hf₁ : (f₁.map id σ τF id).skeleton = S := by
    rw [skeleton_map, skeleton_slotMonomials, hf]
  have inside' : InsideIn a ρ power slice (fun i l => slotU i l ∘ select σ τF)
      (fun i => scaleU i ∘ select σ τF) (f₁.map id σ τF id) := by
    show InsideIn a ρ power slice (fun i l => slotU i l ∘ select σ τF)
      (fun i => scaleU i ∘ select σ τF) ((f.slotMonomials ι slot).map id σ τF id)
    rw [map_slotMonomials ι slot id σ τF f]
    refine InsideIn.slotMonomials ι slot (fun i l => by simp only [hb]) (f.map id σ τF id)
      (fun i γ hγ => ?_) inside
    rw [monomials_map id σ τF f] at hγ
    funext x
    simp only [Function.comp_apply, hm i γ hγ]
  have leaves' : LeavesIn a ρ power slice (fun i l => slotU i l ∘ select σ τF)
      (fun i => scaleU i ∘ select σ τF) B (fun i l => baseW i (τ l)) scaleW order' A
      (f₁.map id σ τF id).Monomials := by
    refine ⟨leaves, fun γ hγ => ?_⟩
    rw [monomials_map, monomials_slotMonomials] at hγ
    exact ((Set.mem_empty_iff_false γ).mp hγ).elim
  obtain ⟨near, grow⟩ := H (f₁.map id σ τF id) hf₁ a ρ power slice
    (fun i l => slotU i l ∘ select σ τF) (fun i => scaleU i ∘ select σ τF)
    (fun i l => baseW i (τ l)) scaleW lim unit ordinary inside' A hA leaves'
  have e1 : (fun i => eval (baseW i) (scaleW i) (f₁.map τ σ τF id)) =
      fun i => eval (fun l => baseW i (τ l)) (scaleW i) (f₁.map id σ τF id) := by
    funext i x
    rw [← map_slots_after τ σ τF f₁]
    exact eval_map_eqOn τ isOpen_univ (fun _ => rfl) (fun _ _ => rfl) _ (mem_univ x)
  have e2 : (fun i => eval (baseU i) (scaleU i) f ∘ select σ τF) =
      fun i => eval (fun l => slotU i l ∘ select σ τF) (scaleU i ∘ select σ τF)
        (f₁.map id σ τF id) := by
    funext i
    rw [eval_select hσ hτ (slotU i) (scaleU i) f₁]
    show eval (baseU i) (scaleU i) f ∘ select σ τF =
      eval (slotU i) (scaleU i) (f.slotMonomials ι slot) ∘ select σ τF
    rw [eval_slotMonomials ι slot (baseU i) (slotU i) (scaleU i) (scaleU i) (hb i) f (hm i)]
  show NearIn a ρ power slice order (A - cost)
      (fun i => eval (baseW i) (scaleW i) (f₁.map τ σ τF id))
      (fun i => eval (baseU i) (scaleU i) f ∘ select σ τF) ∧
    GrowIn a ρ power slice order loss (fun i => eval (baseU i) (scaleU i) f ∘ select σ τF)
  rw [e1, e2]
  exact ⟨near, grow⟩

end PacketFormula

#print axioms PacketFormula.skeleton_map
#print axioms PacketFormula.skeleton_slotMonomials
#print axioms PacketFormula.near_eval_skeleton
#print axioms PacketFormula.near_eval_slotted_skeleton

end Hilbert16.CleanRoom
