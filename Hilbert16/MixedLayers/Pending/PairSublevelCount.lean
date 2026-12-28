import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SmallFactorialDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:345–358`.

On the sublevel set the extreme index difference is at most2t/lam by hpair. Apply the already-proved card_le_of_spread in SeparatedEstimate, or count the integer interval between the least and greatest index. Constants: lambda positive; a sublevel set has at most floor(2t/lambda)+1 elements, without assuming strict positivity of the costs. -/
theorem pairLower_sublevel_card {r : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (ν : Fin (r + 1) → ℝ)
    (hpair : ∀ (j j' : Fin (r + 1)), lam * |(j : ℝ) - (j' : ℝ)| ≤ ν j + ν j')
    (t : ℝ) (ht : 0 ≤ t) :
    (Finset.univ.filter (fun j => ν j ≤ t)).card ≤ ⌊2 * t / lam⌋₊ + 1 := by
  apply card_le_of_spread
  intro j hj j' hj'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
  have h := hpair j j'
  have hspread : |(j : ℝ) - (j' : ℝ)| ≤ 2 * t / lam := by
    rw [le_div_iff₀ hlam]
    nlinarith
  linarith [le_abs_self ((j : ℝ) - (j' : ℝ))]

end Hilbert16.MixedLayers
