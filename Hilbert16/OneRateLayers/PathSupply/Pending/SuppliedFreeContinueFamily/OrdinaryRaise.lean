import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
/-! # Ordinary tests read at a higher order on a later strip -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- An ordinary test, cut to begin at a later point `s`, is an ordinary test of every order `N`
whose positive real jets up to `N` are bounded beyond `s` by a vanishing modulus.

Proof sketch. `O' := { O with domain := O.domain ∩ {z | s < z.re}, start := s, slow_jets := … }`.
`domain_open`: `O.domain_open.inter (isOpen_lt continuous_const Complex.continuous_re)`;
`holomorphic`: `O.holomorphic.mono inter_subset_left`; `real_symmetric`: `(star z).re = z.re`
(`Complex.star_def`, `Complex.conj_re`); `forward_domain`: `O.forward_domain` with
`O.start ≤ s < z.re`; `real_agreement`: `O.real_agreement` on the smaller domain;
`return_to_germ` unchanged; `slow_jets j a ha haN`: `squeeze_zero_norm'` with
`∀ᶠ u in atTop, ‖…‖ ≤ μ.value u` (`eventually_gt_atTop s`, `hjet`) and `μ.tends_zero`. -/
theorem OrdinaryTest.exists_raise {n : ℕ} {b : Space n} {r : ℕ} (O : OrdinaryTest n b r) (N : ℕ)
    (s : ℝ) (hs : O.start ≤ s) (μ : VanishingModulus)
    (hjet : ∀ j (a : ℕ), 0 < a → a ≤ N → ∀ u : ℝ, s < u →
      ‖realJet a (fun v => (O.real_reference v j : ℂ)) u‖ ≤ μ.value u) :
    ∃ O' : OrdinaryTest n b N, O'.domain = O.domain ∩ {z : ℂ | s < z.re} ∧ O'.value = O.value ∧
      O'.start = s ∧ O'.halfWidth = O.halfWidth ∧ O'.real_reference = O.real_reference := by
  refine ⟨{
    domain := O.domain ∩ {z : ℂ | s < z.re}
    domain_open := O.domain_open.inter (isOpen_lt continuous_const Complex.continuous_re)
    value := O.value
    holomorphic := O.holomorphic.mono inter_subset_left
    real_symmetric := fun z hz hzs => O.real_symmetric z hz.1 hzs.1
    start := s
    halfWidth := O.halfWidth
    halfWidth_positive := O.halfWidth_positive
    forward_domain := fun z hz him => ⟨O.forward_domain z (lt_of_le_of_lt hs hz) him, hz⟩
    real_reference := O.real_reference
    real_agreement := fun u hu => O.real_agreement u hu.1
    return_to_germ := O.return_to_germ
    slow_jets := fun j a ha haN =>
      squeeze_zero_norm' (Eventually.mono (eventually_gt_atTop s) fun u hu => hjet j a ha haN u hu)
        μ.tends_zero
  }, rfl, rfl, rfl, rfl, rfl⟩

end Hilbert16.OneRateLayers.PathSupply
