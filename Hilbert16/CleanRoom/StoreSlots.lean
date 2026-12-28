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
/-! # A lifted store whose monomials are read from slots

The lifted store re-indexes the center formula and reads each of its
monomials from a slot. Then only base leaves are compared: the old slots,
and the slots holding corrected monomials, against the center slots and
center monomials read through the common inputs.
Source: `05-elimination.tex:264–300,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {count count' count'' n n' m k k' : ℕ}

/-- Analytic arguments stay inside their domains after the monomials are
read from slots holding their values. -/
theorem InsideIn.slotMonomials {a : ℕ → Space (n + k)} {ρ : ℕ → ℝ} {power : ℕ}
    {slice : ℕ → Set (Space (n + k))}
    {base : ℕ → Fin count → Space (n + k) → ℝ} {scale : ℕ → Space (n + k) → Space m}
    {base' : ℕ → Fin count' → Space (n + k) → ℝ} {scale' : ℕ → Space (n + k) → Space m}
    (τ : Fin count → Fin count') (slot : Space m → Fin count')
    (hb : ∀ i l, base' i (τ l) = base i l) (f : PacketFormula count n m k)
    (hm : ∀ i, ∀ γ ∈ f.Monomials,
      base' i (slot γ) = fun x => Real.exp (-(∑ j, γ j * scale i x j)))
    (h : InsideIn a ρ power slice base scale f) :
    InsideIn a ρ power slice base' scale' (f.slotMonomials τ slot) := by
  induction f with
  | base _ => trivial
  | ordinary _ => trivial
  | const _ => trivial
  | monomial _ => trivial
  | add f g ihf ihg =>
    exact ⟨ihf (fun i γ hγ => hm i γ (Or.inl hγ)) h.1, ihg (fun i γ hγ => hm i γ (Or.inr hγ)) h.2⟩
  | mul f g ihf ihg =>
    exact ⟨ihf (fun i γ hγ => hm i γ (Or.inl hγ)) h.1, ihg (fun i γ hγ => hm i γ (Or.inr hγ)) h.2⟩
  | deriv _ f ih => exact ih hm h
  | freeDeriv _ f ih => exact ih hm h
  | analytic s G U args ih =>
    obtain ⟨inside, hU, hG, w, r, hr, sub, c, hc, ev⟩ := h
    have e : ∀ i l, eval (base' i) (scale' i) ((args l).slotMonomials τ slot) =
        eval (base i) (scale i) (args l) := fun i l =>
      eval_slotMonomials τ slot (base i) (base' i) (scale i) (scale' i) (hb i) (args l)
        (fun γ hγ => hm i γ (Set.mem_iUnion.mpr ⟨l, hγ⟩))
    simp only [PacketFormula.slotMonomials, InsideIn]
    refine ⟨fun l => ih l (fun i γ hγ => hm i γ (Set.mem_iUnion.mpr ⟨l, hγ⟩)) (inside l),
      hU, hG, w, r, hr, sub, c, hc, ?_⟩
    simpa only [e] using ev

/-- The comparison of a lifted store that reads its monomials from slots
with the center store read through the common inputs. Only base leaves
are compared. The costs are fixed by the formula, the selection and the
requested order. -/
theorem near_eval_slotted (B : ℕ) {σ : Fin n → Fin n'} {τF : Fin k → Fin k'}
    (hσ : Function.Injective σ) (hτ : Function.Injective τF)
    (ι : Fin count → Fin count') (slot : Space m → Fin count') (τ : Fin count' → Fin count'')
    (f : PacketFormula count n m k) (order : ℕ) :
    ∃ order' cost loss : ℕ,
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
  obtain ⟨order', cost, loss, H⟩ := near_eval_lifted B hσ hτ τ (f.slotMonomials ι slot) order
  refine ⟨order', cost, loss, fun a ρ power slice baseU scaleU slotU baseW scaleW hb hm lim unit
    ordinary inside A hA leaves => ?_⟩
  have e : ∀ i, eval (slotU i) (scaleU i) (f.slotMonomials ι slot) = eval (baseU i) (scaleU i) f :=
    fun i => eval_slotMonomials ι slot (baseU i) (slotU i) (scaleU i) (scaleU i) (hb i) f (hm i)
  have inside' : InsideIn a ρ power slice (fun i l => slotU i l ∘ select σ τF)
      (fun i => scaleU i ∘ select σ τF) ((f.slotMonomials ι slot).map id σ τF id) := by
    rw [map_slotMonomials ι slot id σ τF f]
    refine InsideIn.slotMonomials ι slot (fun i l => by simp only [hb]) (f.map id σ τF id)
      (fun i γ hγ => ?_) inside
    rw [monomials_map id σ τF f] at hγ
    funext x
    simp only [Function.comp_apply, hm i γ hγ]
  have leaves' : LeavesIn a ρ power slice (fun i l => slotU i l ∘ select σ τF)
      (fun i => scaleU i ∘ select σ τF) B (fun i l => baseW i (τ l)) scaleW order' A
      (f.slotMonomials ι slot).Monomials := by
    refine ⟨leaves, fun γ hγ => ?_⟩
    rw [monomials_slotMonomials] at hγ
    exact ((Set.mem_empty_iff_false γ).mp hγ).elim
  have result := H a ρ power slice slotU scaleU baseW scaleW lim unit ordinary inside' A hA leaves'
  simp only [e] at result
  exact result

end PacketFormula

#print axioms PacketFormula.InsideIn.slotMonomials
#print axioms PacketFormula.near_eval_slotted

end Hilbert16.CleanRoom
