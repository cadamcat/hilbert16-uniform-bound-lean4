import Hilbert16.MixedLayers.SmallFactorialDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:345–358,546–565`.

For the global bound split at ν<=N and use decay/ν<=decay/N otherwise. At rank j>=floor(2N/lam)+1, floor_lt gives lam*j/2>N. Thus ν>N, j>0 and j*decay/ν<=2decay/lam. The max in pairProductBase supplies the requested bound. Constants: weak cutoff d=floor(2N/lam)+1; explicit C=max(1,B,decay/N), K=max(1,2decay/lam). -/
theorem sorted_factor_envelope (lam decay N B : ℝ) (hlam : 0 < lam)
    (hdecay : 0 ≤ decay) (hN : 0 < N) (r : ℕ) (ν f : Fin (r + 1) → ℝ)
    (σ : Equiv.Perm (Fin (r + 1)))
    (hrank : ∀ j : Fin (r + 1), lam * (j : ℝ) / 2 ≤ ν (σ j))
    (hhigh : ∀ j : Fin (r + 1), N < ν j → f j ≤ decay / ν j)
    (hlow : ∀ j : Fin (r + 1), ν j ≤ N → f j ≤ B) :
    (∀ j : Fin (r + 1), f (σ j) ≤ max 1 (max B (decay / N))) ∧
    ∀ j : Fin (r + 1), pairProductLowCount lam N ≤ j.val →
      (j : ℝ) * f (σ j) ≤ pairProductBase lam decay := by
  constructor
  · intro j
    by_cases hlowν : ν (σ j) ≤ N
    · calc
        f (σ j) ≤ B := hlow (σ j) hlowν
        _ ≤ max B (decay / N) := le_max_left _ _
        _ ≤ max 1 (max B (decay / N)) := le_max_right _ _
    · have hhighν : N < ν (σ j) := lt_of_not_ge hlowν
      calc
        f (σ j) ≤ decay / ν (σ j) := hhigh (σ j) hhighν
        _ ≤ decay / N := div_le_div_of_nonneg_left hdecay hN hhighν.le
        _ ≤ max 1 (max B (decay / N)) :=
          (le_max_right _ _).trans (le_max_right _ _)
  · intro j hj
    have hfloor_lt : ⌊2 * N / lam⌋₊ < j.val := by
      unfold pairProductLowCount at hj
      omega
    have hratio_nonneg : 0 ≤ 2 * N / lam := by positivity
    have hratio_lt : 2 * N / lam < (j.val : ℝ) :=
      (Nat.floor_lt hratio_nonneg).mp hfloor_lt
    have hcut : N < lam * (j : ℝ) / 2 := by
      rw [div_lt_iff₀ hlam] at hratio_lt
      nlinarith
    have hjposNat : 0 < j.val := by
      unfold pairProductLowCount at hj
      omega
    have hjpos : 0 < (j : ℝ) := by exact_mod_cast hjposNat
    have hνhigh : N < ν (σ j) := lt_of_lt_of_le hcut (hrank j)
    have hdenpos : 0 < lam * (j : ℝ) / 2 := by positivity
    have hdiv : decay / ν (σ j) ≤ decay / (lam * (j : ℝ) / 2) :=
      div_le_div_of_nonneg_left hdecay hdenpos (hrank j)
    have hcancel :
        (j : ℝ) * (decay / (lam * (j : ℝ) / 2)) = 2 * decay / lam := by
      field_simp [ne_of_gt hlam, ne_of_gt hjpos]
    calc
      (j : ℝ) * f (σ j) ≤ (j : ℝ) * (decay / ν (σ j)) :=
        mul_le_mul_of_nonneg_left (hhigh (σ j) hνhigh) hjpos.le
      _ ≤ (j : ℝ) * (decay / (lam * (j : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hdiv hjpos.le
      _ = 2 * decay / lam := hcancel
      _ ≤ pairProductBase lam decay := by
        exact le_max_right 1 (2 * decay / lam)

end Hilbert16.MixedLayers
