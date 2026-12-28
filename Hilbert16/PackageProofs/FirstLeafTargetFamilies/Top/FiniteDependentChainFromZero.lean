import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteDependentChain
/-!
# Finite dependent choice from a named zero index

A named first band with value zero gives the prescribed first endpoint
without changing the original finite index type.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

/-- The first endpoint is kept literally at the named zero index. -/
theorem leaf_finite_dependent_chain_from_zero {d : ℕ} (A : Fin d → Type)
    (root : Fin d) (zero : root.val = 0)
    (edge : ∀ (p : Fin d) (hp : p.val + 1 < d), A p → A ⟨p.val + 1, hp⟩ → Prop)
    (initial : A root)
    (extend : ∀ (p : Fin d) (hp : p.val + 1 < d) (x : A p), ∃ y, edge p hp x y) :
    ∃ chain : ∀ p, A p, chain root = initial ∧
      ∀ (p : Fin d) (hp : p.val + 1 < d), edge p hp (chain p) (chain ⟨p.val + 1, hp⟩) := by
  cases d with
  | zero => exact Fin.elim0 root
  | succ d =>
    have hroot : root = 0 := Fin.ext zero
    subst root
    obtain ⟨chain, initial_eq, links⟩ := leaf_finite_dependent_chain A
      (fun i x y => edge i.castSucc i.succ.isLt x y) initial
      (fun i x => extend i.castSucc i.succ.isLt x)
    refine ⟨chain, initial_eq, ?_⟩
    intro p hp
    rcases p with ⟨v, hv⟩
    change v + 1 < d + 1 at hp
    exact links ⟨v, by omega⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
