import Mathlib.Data.Fin.Basic
/-!
# Compatible choices along a finite dependent chain

Successive choices retain every previously chosen endpoint. Each edge then
relates the actual two neighboring choices.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

/-- Finite dependent choice with an exact prescribed first endpoint. -/
theorem leaf_finite_dependent_chain {d : ℕ} (A : Fin (d + 1) → Type)
    (edge : ∀ i : Fin d, A i.castSucc → A i.succ → Prop)
    (initial : A 0)
    (extend : ∀ (i : Fin d) (x : A i.castSucc), ∃ y, edge i x y) :
    ∃ chain : ∀ i, A i, chain 0 = initial ∧
      ∀ i : Fin d, edge i (chain i.castSucc) (chain i.succ) := by
  classical
  let next (i : Fin d) (x : A i.castSucc) : A i.succ := (extend i x).choose
  let chain : ∀ i, A i := Fin.induction initial (fun i x => next i x)
  refine ⟨chain, rfl, ?_⟩
  intro i
  change edge i (chain i.castSucc) (next i (chain i.castSucc))
  exact (extend i (chain i.castSucc)).choose_spec

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
