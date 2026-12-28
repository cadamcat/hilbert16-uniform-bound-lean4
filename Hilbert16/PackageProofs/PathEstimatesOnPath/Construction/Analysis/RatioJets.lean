import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapDefs
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.InverseDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set

/- Proof sketch. Leibniz bound `norm_iteratedDeriv_mul_le (𝕜 := ℝ) hU hX hY hw t`, each term
`choose t i * ‖X^(i)‖ * ‖Y^(t-i)‖ ≤ choose t i * (‖X w‖ * (‖Y w‖ * L))` by `hXd` and `hYd`
(indices `≤ t ≤ S`), and `∑ choose t i = 2^t` (`Nat.sum_range_choose`), as in `VJ.mul`. -/
/-- Jets of a product `X Y` when the derivatives of `X` are bounded by `|X|` and those of `Y` by
`L |Y|`. -/
theorem norm_iteratedDeriv_ratio_le {U : Set ℝ} (hU : IsOpen U) {X Y : ℝ → ℂ} (hX : VSm X U)
    (hY : VSm Y U) {w : ℝ} (hw : w ∈ U) {S : ℕ} {L : ℝ}
    (hXd : ∀ i, i ≤ S → ‖iteratedDeriv i X w‖ ≤ ‖X w‖)
    (hYd : ∀ i, i ≤ S → ‖iteratedDeriv i Y w‖ ≤ ‖Y w‖ * L) (t : ℕ) (ht : t ≤ S) :
    ‖iteratedDeriv t (fun v => X v * Y v) w‖ ≤ 2 ^ t * (‖X w‖ * (‖Y w‖ * L)) := by
  refine (norm_iteratedDeriv_mul_le (𝕜 := ℝ) hU hX hY hw t).trans ?_
  have hterm : ∀ i ∈ Finset.range (t + 1),
      (t.choose i : ℝ) * ‖iteratedDeriv i X w‖ * ‖iteratedDeriv (t - i) Y w‖ ≤
        (t.choose i : ℝ) * (‖X w‖ * (‖Y w‖ * L)) := by
    intro i hi
    have hi' : i ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hprod : ‖iteratedDeriv i X w‖ * ‖iteratedDeriv (t - i) Y w‖ ≤
        ‖X w‖ * (‖Y w‖ * L) :=
      mul_le_mul (hXd i (hi'.trans ht))
        (hYd (t - i) ((Nat.sub_le t i).trans ht))
        (norm_nonneg _) (norm_nonneg _)
    calc
      (t.choose i : ℝ) * ‖iteratedDeriv i X w‖ * ‖iteratedDeriv (t - i) Y w‖ =
          (t.choose i : ℝ) *
            (‖iteratedDeriv i X w‖ * ‖iteratedDeriv (t - i) Y w‖) := by ring
      _ ≤ (t.choose i : ℝ) * (‖X w‖ * (‖Y w‖ * L)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hchoose : (∑ i ∈ Finset.range (t + 1), (t.choose i : ℝ)) = 2 ^ t := by
    exact_mod_cast Nat.sum_range_choose t
  rw [hchoose]

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
