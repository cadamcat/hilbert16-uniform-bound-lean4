import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
/-! # Differentiated Taylor comparisons depend on the real reference germs -/

noncomputable section

namespace Hilbert16.Blueprint

open Filter Set Hilbert16.OneRateLayers.PathSupply
open scoped Topology

/-- Replacing the total real reference by the same germs at the real parts
read by the rooms preserves the differentiated Taylor comparisons. -/
theorem OrdinaryDerivativeTaylor.restrictReferenceGerms {m n N N' M M' : ℕ}
    {b : Space n} {ι κ : Type} {ordinary : ι → OrdinaryTest n b N}
    {ordinary' : κ → OrdinaryTest n b N'} {room : ι → Bool → Fin m → Set ℂ}
    {room' : κ → Bool → Fin m → Set ℂ}
    (H : OrdinaryDerivativeTaylor ordinary room M) (index : κ → ι)
    (value : ∀ i, (ordinary' i).value = (ordinary (index i)).value)
    (rooms : ∀ i sign j, room' i sign j ⊆ room (index i) sign j)
    (order : M' ≤ M)
    (reference : ∀ i sign band j (u v : ℝ), (u : ℂ) + Complex.I * v ∈ room' i sign band →
      (fun x => ((ordinary' i).real_reference x j : ℂ)) =ᶠ[𝓝 u]
        (fun x => ((ordinary (index i)).real_reference x j : ℂ))) :
    OrdinaryDerivativeTaylor ordinary' room' M' := by
  obtain ⟨K, nonneg, bounds⟩ := H
  refine ⟨K, nonneg, ?_⟩
  intro i sign band j u v inside
  obtain ⟨jets, comparison⟩ := bounds (index i) sign band j u v (rooms i sign band inside)
  have cap : max 1 M' ≤ max 1 M := max_le_max le_rfl order
  have sameJet (p : ℕ) := realJet_congr_nhds (reference i sign band j u v inside) p
  have sameTaylor (q : ℕ) :
      realTaylor q (fun x => ((ordinary' i).real_reference x j : ℂ)) u =
        realTaylor q (fun x => ((ordinary (index i)).real_reference x j : ℂ)) u := by
    funext y
    simp only [realTaylor, sameJet]
  refine ⟨fun p positive hp => ?_, fun q p hq positive hp => ?_⟩
  · rw [sameJet p]
    exact jets p positive (hp.trans cap)
  · rw [value i, sameTaylor q]
    exact comparison q p (hq.trans cap) positive hp

end Hilbert16.Blueprint
