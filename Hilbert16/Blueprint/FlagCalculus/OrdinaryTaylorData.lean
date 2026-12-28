import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Ordinary finite Taylor data on named forward regions -/

namespace Hilbert16.Blueprint

/-- Common real jets, vanishing moduli and complex Taylor errors belong to
one finite family before any samples. The regions, starts and anchors are named
independently of the packet record. Real jets and Taylor errors are bounded on the full forward
range; the positive-order jets are small on every fixed window about the anchors.
Source: 04-calculus.tex:46–57,695–711. -/
structure OrdinaryTaylorControlData {m n N : ℕ} {b : Space n} {ι : Type}
    (ordinary : ι → OrdinaryTest n b N) (region : ι → Bool → Fin m → Set ℂ)
    (forward : ι → ℝ) (anchor : ι → ℝ) (M : ℕ) where
  constant : ℝ
  constant_positive : 0 < constant
  smallJets : ℝ → VanishingModulus
  real_jet_bound : ∀ i j a, a ≤ M → ∀ u : ℝ,
    (u : ℂ) ∈ (ordinary i).domain → forward i ≤ u →
      ‖realJet a (fun v => ((ordinary i).real_reference v j : ℂ)) u‖ ≤ constant
  positive_jet_small : ∀ (L : ℝ) i j a, 0 < a → a ≤ M → ∀ u : ℝ,
    (u : ℂ) ∈ (ordinary i).domain → forward i ≤ u → |u - anchor i| ≤ L →
      ‖realJet a (fun v => ((ordinary i).real_reference v j : ℂ)) u‖ ≤ (smallJets L).value u
  comparison : ∀ i sign band j (u v : ℝ),
    (u : ℂ) + Complex.I * v ∈ region i sign band →
      forward i ≤ u →
      ‖(ordinary i).value ((u : ℂ) + Complex.I * v) j -
        realTaylor M (fun w => ((ordinary i).real_reference w j : ℂ)) u v‖ ≤
          constant * |v| ^ (M + 1)

/-- Taylor data from given forward starts hold from any later starts. -/
def OrdinaryTaylorControlData.mono {m n N : ℕ} {b : Space n} {ι : Type}
    {ordinary : ι → OrdinaryTest n b N} {region : ι → Bool → Fin m → Set ℂ}
    {forward forward' : ι → ℝ} {anchor : ι → ℝ} {M : ℕ}
    (T : OrdinaryTaylorControlData ordinary region forward anchor M)
    (h : ∀ i, forward i ≤ forward' i) :
    OrdinaryTaylorControlData ordinary region forward' anchor M where
  constant := T.constant
  constant_positive := T.constant_positive
  smallJets := T.smallJets
  real_jet_bound i j a ha u hu hf := T.real_jet_bound i j a ha u hu ((h i).trans hf)
  positive_jet_small L i j a ha hM u hu hf hL :=
    T.positive_jet_small L i j a ha hM u hu ((h i).trans hf) hL
  comparison i sign band j u v huv hf := T.comparison i sign band j u v huv ((h i).trans hf)

end Hilbert16.Blueprint
