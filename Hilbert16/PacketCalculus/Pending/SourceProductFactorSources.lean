import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Exact recursive source occurrences of a product's two factors -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem polyTransitionSources_transitive_local (A : PacketTuple C s)
    (sign : Bool) (j : Fin m) (p q r : PacketPolynomial s)
    (α β γ : Space j.val) (M N L : ℝ)
    (hq : (q, β, N) ∈ polyTransitionSources A sign p j α M)
    (hr : (r, γ, L) ∈ polyTransitionSources A sign q j β N) :
    (r, γ, L) ∈ polyTransitionSources A sign p j α M := by
  induction p generalizing q r α β γ M N L with
  | constant c =>
      simp only [polyTransitionSources, List.mem_singleton] at hq
      cases hq
      exact hr
  | input e =>
      simp only [polyTransitionSources, List.mem_singleton] at hq
      cases hq
      exact hr
  | add f g ihf ihg =>
      change (q, β, N) ∈ (.add f g, α, M) ::
        (polyTransitionSources A sign f j α M ++
          polyTransitionSources A sign g j α M) at hq
      simp only [List.mem_cons, List.mem_append] at hq
      rcases hq with hhead | hf | hg
      · cases hhead
        exact hr
      · exact List.mem_cons_of_mem _ (List.mem_append_left _
          (ihf q r α β γ M N L hf hr))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _
          (ihg q r α β γ M N L hg hr))
  | mul f g ihf ihg =>
      change (q, β, N) ∈ (.mul f g, α, M) ::
        (rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α).toList.flatMap
          (fun v => polyTransitionSources A sign f j v.1
              (max 0 M - min 0 (childLowerBound (polyRawFamily A g).tree sign j v.2) + 1) ++
            polyTransitionSources A sign g j v.2
              (max 0 M - min 0 (childLowerBound (polyRawFamily A f).tree sign j v.1) + 1)) at hq
      simp only [List.mem_cons] at hq
      rcases hq with hhead | htail
      · cases hhead
        exact hr
      · rw [List.mem_flatMap] at htail
        rcases htail with ⟨v, hv, hsrc⟩
        rw [List.mem_append] at hsrc
        rcases hsrc with hf | hg
        · apply List.mem_cons_of_mem
          apply List.mem_flatMap.mpr
          refine ⟨v, hv, ?_⟩
          exact List.mem_append_left _ (ihf q r v.1 β γ
            (max 0 M - min 0 (childLowerBound (polyRawFamily A g).tree sign j v.2) + 1)
            N L hf hr)
        · apply List.mem_cons_of_mem
          apply List.mem_flatMap.mpr
          refine ⟨v, hv, ?_⟩
          exact List.mem_append_right _ (ihg q r v.2 β γ
            (max 0 M - min 0 (childLowerBound (polyRawFamily A f).tree sign j v.1) + 1)
            N L hg hr)

/- Source: 04-calculus.tex:280–304.
The local transitivity induction follows the defining source lists. At the
actual parent fiber u, cons/flatMap/append membership and self-membership put
each factor in the product's list. Reinsert u.property through Finset.mem_toList,
keeping both literal deeper budgets.
-/
/-- Every actual parent product fiber supplies both factors at their exact
deeper budgets in the original source list.
Source: 04-calculus.tex:280–304. -/
theorem polySourceProductFactors_mem (A : PacketTuple C s) (sign : Bool)
    (j : Fin m) (p f g : PacketPolynomial s) (α β : Space j.val) (M N : ℝ)
    (hmul : (.mul f g, β, N) ∈ polyTransitionSources A sign p j α M)
    (u : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc β) :
    (f, u.val.1,
        max 0 N - min 0 (childLowerBound (polyRawFamily A g).tree sign j u.val.2) + 1) ∈
      polyTransitionSources A sign p j α M ∧
    (g, u.val.2,
        max 0 N - min 0 (childLowerBound (polyRawFamily A f).tree sign j u.val.1) + 1) ∈
      polyTransitionSources A sign p j α M := by
  have hleft :
      (f, u.val.1,
        max 0 N - min 0 (childLowerBound (polyRawFamily A g).tree sign j u.val.2) + 1) ∈
        polyTransitionSources A sign (.mul f g) j β N := by
    change (f, u.val.1,
        max 0 N - min 0 (childLowerBound (polyRawFamily A g).tree sign j u.val.2) + 1) ∈
      (.mul f g, β, N) ::
        (rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc β).toList.flatMap
          (fun q => polyTransitionSources A sign f j q.1
              (max 0 N - min 0 (childLowerBound (polyRawFamily A g).tree sign j q.2) + 1) ++
            polyTransitionSources A sign g j q.2
              (max 0 N - min 0 (childLowerBound (polyRawFamily A f).tree sign j q.1) + 1))
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨u.val, Finset.mem_toList.mpr u.property, ?_⟩
    exact List.mem_append_left _ (polyTransitionSources_self A f sign j u.val.1 _)
  have hright :
      (g, u.val.2,
        max 0 N - min 0 (childLowerBound (polyRawFamily A f).tree sign j u.val.1) + 1) ∈
        polyTransitionSources A sign (.mul f g) j β N := by
    change (g, u.val.2,
        max 0 N - min 0 (childLowerBound (polyRawFamily A f).tree sign j u.val.1) + 1) ∈
      (.mul f g, β, N) ::
        (rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc β).toList.flatMap
          (fun q => polyTransitionSources A sign f j q.1
              (max 0 N - min 0 (childLowerBound (polyRawFamily A g).tree sign j q.2) + 1) ++
            polyTransitionSources A sign g j q.2
              (max 0 N - min 0 (childLowerBound (polyRawFamily A f).tree sign j q.1) + 1))
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨u.val, Finset.mem_toList.mpr u.property, ?_⟩
    exact List.mem_append_right _ (polyTransitionSources_self A g sign j u.val.2 _)
  exact ⟨polyTransitionSources_transitive_local A sign j p (.mul f g) f α β u.val.1 M N _ hmul hleft,
    polyTransitionSources_transitive_local A sign j p (.mul f g) g α β u.val.2 M N _ hmul hright⟩

end Hilbert16.PacketCalculus.SourceAlgebra
