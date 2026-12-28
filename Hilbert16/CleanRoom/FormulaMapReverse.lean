import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
/-! # Re-indexing the base slots of reverse Taylor polynomials

Re-indexing the base slots of a formula commutes with powers, with
iterated ordinary derivatives and with the reverse Taylor polynomial in
an ordinary coordinate. Source: `05-elimination.tex:264–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {count count' n m k k' m' : ℕ}

theorem map_pow (τ : Fin count → Fin count') (σ : Fin n → Fin n) (τF : Fin k → Fin k')
    (ρ : Space m → Space m') (g : PacketFormula count n m k) :
    ∀ j : ℕ, (g.pow j).map τ σ τF ρ = (g.map τ σ τF ρ).pow j
  | 0 => rfl
  | j + 1 => by
    simp only [pow, map]
    rw [map_pow τ σ τF ρ g j]

theorem map_deriv_iterate (τ : Fin count → Fin count') (τF : Fin k → Fin k')
    (ρ : Space m → Space m') (w : Fin n) (f : PacketFormula count n m k) :
    ∀ j : ℕ, ((PacketFormula.deriv w)^[j] f).map τ id τF ρ =
      (PacketFormula.deriv w)^[j] (f.map τ id τF ρ)
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [map, id]
    rw [map_deriv_iterate τ τF ρ w f j]

theorem map_reverseTaylor (τ : Fin count → Fin count') (f : PacketFormula count n m k)
    (w : Fin n) : ∀ J : ℕ,
      (f.reverseTaylor w J).map τ id id id = (f.map τ id id id).reverseTaylor w J
  | 0 => rfl
  | J + 1 => by
    simp only [reverseTaylor, map]
    rw [map_reverseTaylor τ f w J, map_pow, map_deriv_iterate]
    rfl

#print axioms map_pow
#print axioms map_deriv_iterate
#print axioms map_reverseTaylor

end Hilbert16.CleanRoom.PacketFormula
