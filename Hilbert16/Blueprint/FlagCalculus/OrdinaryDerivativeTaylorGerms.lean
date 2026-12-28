import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
/-! # Differentiated Taylor comparisons depend on the real reference germs -/

set_option autoImplicit false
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

/-- Projecting coordinates, or adding constant coordinates, retains all
differentiated Taylor comparisons at the old common constant. -/
theorem OrdinaryDerivativeTaylor.coordinates {m n n' N N' M M' : ℕ}
    {b : Space n} {b' : Space n'} {ι : Type}
    {ordinary : ι → OrdinaryTest n b N} {ordinary' : ι → OrdinaryTest n' b' N'}
    {room room' : ι → Bool → Fin m → Set ℂ}
    (H : OrdinaryDerivativeTaylor ordinary room M)
    (rooms : ∀ i sign j, room' i sign j ⊆ room i sign j) (order : M' ≤ M)
    (coordinate : ∀ i j,
      (∃ l : Fin n,
        (fun z => (ordinary' i).value z j) = (fun z => (ordinary i).value z l) ∧
        (fun u => ((ordinary' i).real_reference u j : ℂ)) =
          (fun u => ((ordinary i).real_reference u l : ℂ))) ∨
      ∃ c : ℂ,
        (fun z => (ordinary' i).value z j) = (fun _ => c) ∧
        (fun u => ((ordinary' i).real_reference u j : ℂ)) = (fun _ => c)) :
    OrdinaryDerivativeTaylor ordinary' room' M' := by
  obtain ⟨K, nonneg, bounds⟩ := H
  refine ⟨K, nonneg, ?_⟩
  intro i sign band j u v inside
  rcases coordinate i j with ⟨l, value, reference⟩ | ⟨c, value, reference⟩
  · have cap : max 1 M' ≤ max 1 M := max_le_max le_rfl order
    obtain ⟨jets, comparison⟩ := bounds i sign band l u v (rooms i sign band inside)
    refine ⟨fun p positive hp => ?_, fun q p hq positive hp => ?_⟩
    · rw [reference]
      exact jets p positive (hp.trans cap)
    · change ‖realJet p ((fun z => (ordinary' i).value z j) ∘
          (fun y : ℝ => (u : ℂ) + Complex.I * y)) v -
        realJet p (realTaylor q (fun x => ((ordinary' i).real_reference x j : ℂ)) u) v‖ ≤ _
      rw [value, reference]
      exact comparison q p (hq.trans cap) positive hp
  · have constJet (p : ℕ) (positive : 0 < p) (x : ℝ) :
        realJet p (fun _ => c) x = 0 := by
      rw [realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_const, if_neg positive.ne']
    have poly (q : ℕ) : realTaylor q (fun _ : ℝ => c) u = fun _ => c := by
      funext y
      rw [realTaylor, Finset.sum_range_succ']
      have zeroSum : (∑ p ∈ Finset.range q, (Complex.I * (y : ℂ)) ^ (p + 1) /
          ((p + 1).factorial : ℂ) * realJet (p + 1) (fun _ => c) u) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        rw [constJet (p + 1) (Nat.succ_pos _) u, mul_zero]
      rw [zeroSum]
      simp [realJet]
    refine ⟨fun p positive _ => ?_, fun q p _ positive _ => ?_⟩
    · rw [reference, constJet p positive]
      simpa using nonneg
    · change ‖realJet p ((fun z => (ordinary' i).value z j) ∘
          (fun y : ℝ => (u : ℂ) + Complex.I * y)) v -
        realJet p (realTaylor q (fun x => ((ordinary' i).real_reference x j : ℂ)) u) v‖ ≤ _
      rw [value, reference, poly]
      change ‖realJet p (fun _ => c) v - realJet p (fun _ => c) v‖ ≤ _
      simpa using mul_nonneg nonneg (pow_nonneg (abs_nonneg v) (q + 1 - p))

#print axioms OrdinaryDerivativeTaylor.restrictReferenceGerms
#print axioms OrdinaryDerivativeTaylor.coordinates

end Hilbert16.Blueprint
