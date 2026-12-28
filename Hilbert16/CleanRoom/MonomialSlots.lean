import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
/-! # Monomial leaves read from base slots

A lifted store cannot read its monomials from the current scales: at a
lifted point they differ from the center monomials already at first
order. Instead each monomial leaf is read from a base slot that holds a
corrected copy of that monomial. The substituted formula has no monomial
leaves, and with the monomial values in those slots it evaluates to the
original formula. Source: `05-elimination.tex:264–300`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {count count' n m k : ℕ}

/-- Re-index the base leaves by `τ` and read each monomial leaf from the
base slot `slot γ`. -/
def slotMonomials (τ : Fin count → Fin count') (slot : Space m → Fin count') :
    PacketFormula count n m k → PacketFormula count' n m k
  | .base i => .base (τ i)
  | .ordinary j => .ordinary j
  | .const c => .const c
  | .monomial γ => .base (slot γ)
  | .add f g => .add (slotMonomials τ slot f) (slotMonomials τ slot g)
  | .mul f g => .mul (slotMonomials τ slot f) (slotMonomials τ slot g)
  | .deriv j f => .deriv j (slotMonomials τ slot f)
  | .freeDeriv j f => .freeDeriv j (slotMonomials τ slot f)
  | .analytic s G U args => .analytic s G U fun i => slotMonomials τ slot (args i)

/-- The substituted formula reads no monomial. -/
theorem monomials_slotMonomials (τ : Fin count → Fin count') (slot : Space m → Fin count')
    (f : PacketFormula count n m k) : (f.slotMonomials τ slot).Monomials = ∅ := by
  induction f with
  | base _ => rfl
  | ordinary _ => rfl
  | const _ => rfl
  | monomial _ => rfl
  | add f g ihf ihg => simp only [slotMonomials, Monomials, ihf, ihg, Set.union_empty]
  | mul f g ihf ihg => simp only [slotMonomials, Monomials, ihf, ihg, Set.union_empty]
  | deriv _ f ih => simpa only [slotMonomials, Monomials] using ih
  | freeDeriv _ f ih => simpa only [slotMonomials, Monomials] using ih
  | analytic s G U args ih => simp only [slotMonomials, Monomials, ih, Set.iUnion_empty]

/-- With the monomial values in their slots, the substituted formula
evaluates to the original one. -/
theorem eval_slotMonomials (τ : Fin count → Fin count') (slot : Space m → Fin count')
    (base : Fin count → Space (n + k) → ℝ) (base' : Fin count' → Space (n + k) → ℝ)
    (scale scale' : Space (n + k) → Space m) (hb : ∀ i, base' (τ i) = base i)
    (f : PacketFormula count n m k)
    (hm : ∀ γ ∈ f.Monomials, base' (slot γ) = fun x => Real.exp (-(∑ i, γ i * scale x i))) :
    eval base' scale' (f.slotMonomials τ slot) = eval base scale f := by
  induction f with
  | base i => exact hb i
  | ordinary _ => rfl
  | const _ => rfl
  | monomial γ => exact hm γ (Set.mem_singleton γ)
  | add f g ihf ihg =>
    have ef := ihf fun γ h => hm γ (Or.inl h)
    have eg := ihg fun γ h => hm γ (Or.inr h)
    funext x
    simp only [slotMonomials, eval, ef, eg]
  | mul f g ihf ihg =>
    have ef := ihf fun γ h => hm γ (Or.inl h)
    have eg := ihg fun γ h => hm γ (Or.inr h)
    funext x
    simp only [slotMonomials, eval, ef, eg]
  | deriv j f ih =>
    have e := ih hm
    funext x
    simp only [slotMonomials, eval, e]
  | freeDeriv j f ih =>
    have e := ih hm
    funext x
    simp only [slotMonomials, eval, e]
  | analytic s G U args ih =>
    have e : ∀ i, eval base' scale' ((args i).slotMonomials τ slot) = eval base scale (args i) :=
      fun i => ih i fun γ h => hm γ (Set.mem_iUnion.mpr ⟨i, h⟩)
    funext x
    simp only [slotMonomials, eval, e]

/-- The substitution commutes with re-indexing the inputs. -/
theorem map_slotMonomials {count'' n' k' : ℕ} (τ : Fin count → Fin count')
    (slot : Space m → Fin count') (τ' : Fin count' → Fin count'') (σ : Fin n → Fin n')
    (τF : Fin k → Fin k') (f : PacketFormula count n m k) :
    (f.slotMonomials τ slot).map τ' σ τF id =
      (f.map id σ τF id).slotMonomials (τ' ∘ τ) (τ' ∘ slot) := by
  induction f with
  | base _ => rfl
  | ordinary _ => rfl
  | const _ => rfl
  | monomial _ => rfl
  | add f g ihf ihg => simp only [slotMonomials, map, ihf, ihg]
  | mul f g ihf ihg => simp only [slotMonomials, map, ihf, ihg]
  | deriv _ f ih => simp only [slotMonomials, map, ih]
  | freeDeriv _ f ih => simp only [slotMonomials, map, ih]
  | analytic s G U args ih => simp only [slotMonomials, map, ih]

end PacketFormula

#print axioms PacketFormula.monomials_slotMonomials
#print axioms PacketFormula.eval_slotMonomials
#print axioms PacketFormula.map_slotMonomials

end Hilbert16.CleanRoom
