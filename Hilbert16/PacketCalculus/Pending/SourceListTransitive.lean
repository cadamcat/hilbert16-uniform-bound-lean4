import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Descendants of actual polynomial transition sources -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:280–304.
Induct on p, generalizing q, r and all prefixes and budgets. Split cons,
append and flatMap membership in polyTransitionSources. The head case
substitutes q/beta/N and returns hr. For descendants use the induction
hypothesis at the SAME factor prefix and deepened factor budget, then
reinsert the actual fiber's membership. No preparation is changed.
-/
/-- Sources of an actual recursive source are sources of the original
transition, with their exact prefixes and budgets.
Source: 04-calculus.tex:280–304. -/
theorem polyTransitionSources_transitive (A : PacketTuple C s) (sign : Bool)
    (j : Fin m) (p q r : PacketPolynomial s)
    (α β γ : Space j.val) (M N L : ℝ)
    (hq : (q, β, N) ∈ polyTransitionSources A sign p j α M)
    (hr : (r, γ, L) ∈ polyTransitionSources A sign q j β N) :
    (r, γ, L) ∈ polyTransitionSources A sign p j α M := by
  induction p generalizing α M q β N r γ L with
  | constant c =>
      simp only [polyTransitionSources, List.mem_singleton] at hq
      rcases hq with ⟨rfl, rfl, rfl⟩
      exact hr
  | input e =>
      simp only [polyTransitionSources, List.mem_singleton] at hq
      rcases hq with ⟨rfl, rfl, rfl⟩
      exact hr
  | add f g ihf ihg =>
      simp only [polyTransitionSources, List.mem_cons] at hq
      rcases hq with hhead | htail
      · rcases hhead with ⟨rfl, rfl, rfl⟩
        exact hr
      · simp only [List.mem_append] at htail
        rcases htail with hleft | hright
        · apply List.mem_cons.mpr
          right
          apply List.mem_append.mpr
          left
          exact ihf _ _ _ _ _ _ _ _ hleft hr
        · apply List.mem_cons.mpr
          right
          apply List.mem_append.mpr
          right
          exact ihg _ _ _ _ _ _ _ _ hright hr
  | mul f g ihf ihg =>
      simp only [polyTransitionSources, List.mem_cons] at hq
      rcases hq with hhead | htail
      · rcases hhead with ⟨rfl, rfl, rfl⟩
        exact hr
      · rcases List.mem_flatMap.mp htail with ⟨fib, hfib, hchild⟩
        simp only [List.mem_append] at hchild
        rcases hchild with hleft | hright
        · apply List.mem_cons.mpr
          right
          apply List.mem_flatMap.mpr
          refine ⟨fib, hfib, ?_⟩
          apply List.mem_append.mpr
          left
          exact ihf _ _ _ _ _ _ _ _ hleft hr
        · apply List.mem_cons.mpr
          right
          apply List.mem_flatMap.mpr
          refine ⟨fib, hfib, ?_⟩
          apply List.mem_append.mpr
          right
          exact ihg _ _ _ _ _ _ _ _ hright hr

end Hilbert16.PacketCalculus.SourceAlgebra
