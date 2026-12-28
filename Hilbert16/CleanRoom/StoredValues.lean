import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.StoredFactors
/-! # Exact collection of current monomials at a use of a scalar slot -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {d n m k : ℕ} (f : PacketFormula d n m k)
    (known : ℕ → Option (Space m)) (base : Fin d → Space (n+k) → ℝ)
    (scale : Space (n+k) → Space m)

theorem pureExponent_value (x : Space (n+k))
    (valid : ∀ i : Fin d, ∀ γ, known i.val = some γ →
      base i x = Real.exp (-(∑ j, γ j * scale x j)))
    (γ : Space m) (eq : f.pureExponent known = some γ) :
    f.eval base scale x = Real.exp (-(∑ j, γ j * scale x j)) := by
  induction f generalizing γ with
  | base i => exact valid i γ eq
  | monomial ν =>
    have same : ν = γ := Option.some.inj eq
    subst γ
    rfl
  | mul f g ih jh =>
    rw [pureExponent] at eq
    obtain ⟨a,ha,rest⟩ := from_bind eq
    obtain ⟨b,hb,h⟩ := from_bind rest
    have same : a + b = γ := Option.some.inj h
    subst γ
    simp only [eval,ih a ha,jh b hb,Pi.add_apply,add_mul,Finset.sum_add_distrib,
      neg_add,Real.exp_add]
  | _ => simp [pureExponent] at eq

theorem pureExponent_reindex :
    (f.map id id id (fun γ => γ ∘ Fin.cast (rfl : m = m))).pureExponent known =
      f.pureExponent known := by
  suffices eq : f.map id id id (id : Space m → Space m) = f by
    change (f.map id id id id).pureExponent known = _
    rw [eq]
  induction f <;> simp [map, *]

/-- Substitution in an independent derivative is justified on
the actual open product, where the stored functions coincide.
Source: `05-elimination.tex:264–281,283–293,452–461`. -/
theorem expose_value (U : Set (Space (n+k))) (op : IsOpen U)
    (valid : ∀ x ∈ U, ∀ i : Fin d, ∀ γ, known i.val = some γ →
      base i x = Real.exp (-(∑ j, γ j * scale x j))) :
    EqOn ((f.expose known).eval base scale) (f.eval base scale) U := by
  induction f with
  | base i =>
    intro x hx
    rw [expose]
    split
    · rename_i γ eq
      exact (valid x hx i γ eq).symm
    · rfl
  | const _ | monomial _ | ordinary _ => exact fun _ _ => rfl
  | add f g ih jh | mul f g ih jh =>
    intro x hx
    simp only [expose,eval,ih hx,jh hx]
  | deriv i f ih | freeDeriv i f ih =>
    intro x hx
    have same : (f.expose known).eval base scale =ᶠ[𝓝 x] f.eval base scale := by
      filter_upwards [op.mem_nhds hx] with y hy
      exact ih hy
    simp only [expose,eval,same.fderiv_eq (𝕜 := ℝ)]
  | analytic s G O fs ih =>
    intro x hx
    simp only [expose,eval,fun i => ih i hx]

#print axioms pureExponent_value
#print axioms expose_value

end Hilbert16.CleanRoom.PacketFormula
