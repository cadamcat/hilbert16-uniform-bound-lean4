import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
/-! # Ordinary tests with the same value have the same real jets far out -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Two ordinary tests with the same value have the same real jets at every real point beyond both
starts.

Proof sketch. For `v > max O.start O₁.start`, `(v : ℂ)` lies in both domains (`forward_domain`,
`|(v : ℂ).im| = 0 < halfWidth`), so `real_agreement` of both and `hv` give
`(O.real_reference v j : ℂ) = (O₁.real_reference v j : ℂ)` (`congrFun … j`). This holds on the
neighbourhood `Ioi (max O.start O₁.start)` of `u` (`Ioi_mem_nhds`), so `realJet_congr_nhds`
(PathSupply/Pending/JetCongr.lean:14) concludes. -/
theorem OrdinaryTest.realJet_eq_of_value_eq {n : ℕ} {b : Space n} {r r' : ℕ}
    (O : OrdinaryTest n b r) (O₁ : OrdinaryTest n b r') (hv : O₁.value = O.value) (u : ℝ)
    (hu : O.start < u) (hu₁ : O₁.start < u) (j : Fin n) (a : ℕ) :
    realJet a (fun v => (O.real_reference v j : ℂ)) u =
      realJet a (fun v => (O₁.real_reference v j : ℂ)) u := by
  -- Beyond both starts, the two real references agree in every coordinate.
  have hagree : ∀ v : ℝ, max O.start O₁.start < v → ∀ k : Fin n,
      (O.real_reference v k : ℂ) = (O₁.real_reference v k : ℂ) := by
    intro v hm k
    have hO : O.start < v := lt_of_le_of_lt (le_max_left _ _) hm
    have hO₁ : O₁.start < v := lt_of_le_of_lt (le_max_right _ _) hm
    have hvO : (v : ℂ) ∈ O.domain :=
      O.forward_domain (v : ℂ) (by simpa using hO) (by simpa using O.halfWidth_positive)
    have hvO₁ : (v : ℂ) ∈ O₁.domain :=
      O₁.forward_domain (v : ℂ) (by simpa using hO₁) (by simpa using O₁.halfWidth_positive)
    have h1 := O.real_agreement v hvO
    have h2 := O₁.real_agreement v hvO₁
    have h3 : O₁.value (v : ℂ) = O.value (v : ℂ) := congrFun hv (v : ℂ)
    exact congrFun (h1.symm.trans (h3.symm.trans h2)) k
  -- Hence the two germs agree on a neighbourhood of `u`, and so do their real jets.
  have hev : (fun v : ℝ => (O.real_reference v j : ℂ)) =ᶠ[𝓝 u]
      (fun v : ℝ => (O₁.real_reference v j : ℂ)) := by
    filter_upwards [Ioi_mem_nhds (max_lt hu hu₁)] with v hv'
    exact hagree v hv' j
  exact realJet_congr_nhds hev a

end Hilbert16.OneRateLayers.PathSupply
