import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. `room.compact_closure.isBounded` gives `R` with `‖w‖ ≤ R` on
`closure room.smaller ⊇ room.smaller` (`isBounded_iff_forall_norm_le`); for real points
`|x j| = ‖(x j : ℂ)‖ ≤ ‖fun j => (x j : ℂ)‖ ≤ R` (`norm_le_pi_norm`), and likewise for the germ
`room.contains_germ`. Take `K := 2 * max R 0`. -/
/-- Real points of the smaller ordinary box and the germ are uniformly bounded. -/
theorem ordinaryRoom_bounded {n : ℕ} {b : Space n} (room : OrdinaryRoom n b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Space n, (fun j => (x j : ℂ)) ∈ room.smaller →
      ∀ j, |x j - b j| ≤ K ∧ |b j| ≤ K := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp room.compact_closure.isBounded
  let germ : ComplexSpace n := fun j => (b j : ℂ)
  let K : ℝ := 2 * max R 0
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hRleK : R ≤ K := by
    dsimp [K]
    nlinarith [le_max_left R 0]
  have hsum : R + R ≤ K := by
    dsimp [K]
    nlinarith [le_max_left R 0]
  have hgermBound : ‖germ‖ ≤ R := hR germ (subset_closure room.contains_germ)
  refine ⟨K, hK, ?_⟩
  intro x hx j
  have hxBound : ‖(fun i => (x i : ℂ))‖ ≤ R := hR _ (subset_closure hx)
  have hxCoord : |x j| ≤ R := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (norm_le_pi_norm (fun i => (x i : ℂ)) j).trans hxBound
  have hbCoord : |b j| ≤ R := by
    simpa only [germ, Complex.norm_real, Real.norm_eq_abs] using
      (norm_le_pi_norm germ j).trans hgermBound
  have hdiff : |x j - b j| ≤ R + R := by
    calc
      |x j - b j| = ‖(x j : ℂ) - (b j : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖(x j : ℂ)‖ + ‖(b j : ℂ)‖ := norm_sub_le _ _
      _ = |x j| + |b j| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R + R := add_le_add hxCoord hbCoord
  exact ⟨hdiff.trans hsum, hbCoord.trans hRleK⟩

end Hilbert16.OneRateLayers.PathSupply
