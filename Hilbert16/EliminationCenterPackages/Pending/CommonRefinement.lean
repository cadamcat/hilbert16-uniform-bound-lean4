import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
/-!
# A common refinement for finitely many request properties

Finitely many properties of requests, each stable under refinement and each
reachable by refining an arbitrary request, hold together after one
refinement. Source: `04-calculus.tex:34–77`.
-/

noncomputable section

namespace Hilbert16.EliminationCenterPackages

open Set Filter
open Hilbert16.Blueprint

/- Proof sketch. Induction over `Finset.univ : Finset ι` (`Finset.induction_on`) proving
`∀ s : Finset ι, ∃ R', R.Refines R' ∧ ∀ i ∈ s, P i R'`: the empty case is `R` itself
(reflexivity of `Refines`: all fields `Subset.rfl` / `le_rfl`); in the insert step refine the
current `R'` by `hexists a R'`, compose with `EliminationCharts.requestRefines_trans`, and keep the
old properties by `hmono`. -/
theorem request_common_refinement {m n k : ℕ} {b : Space n} {ι : Type} [Fintype ι]
    (P : ι → PacketRequest m n k b → Prop)
    (hmono : ∀ i (R R' : PacketRequest m n k b), R.Refines R' → P i R → P i R')
    (hexists : ∀ i (R : PacketRequest m n k b), ∃ R' : PacketRequest m n k b, R.Refines R' ∧ P i R')
    (R : PacketRequest m n k b) :
    ∃ R' : PacketRequest m n k b, R.Refines R' ∧ ∀ i, P i R' := by
  classical
  have hfinite : ∀ s : Finset ι,
      ∃ R' : PacketRequest m n k b, R.Refines R' ∧ ∀ i ∈ s, P i R' := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨R, by
          exact ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl,
            fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl,
            Subset.rfl, Subset.rfl, fun _ h => h⟩, by simp⟩
    | @insert i s hi ih =>
        obtain ⟨S, hRS, hPs⟩ := ih
        obtain ⟨T, hST, hPi⟩ := hexists i S
        refine ⟨T, Hilbert16.EliminationCharts.requestRefines_trans hRS hST, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hji | hjs
        · cases hji
          exact hPi
        · exact hmono j S T hST (hPs j hjs)
  obtain ⟨R', hRR', hP⟩ := hfinite Finset.univ
  exact ⟨R', hRR', fun i => hP i (Finset.mem_univ i)⟩

end Hilbert16.EliminationCenterPackages
