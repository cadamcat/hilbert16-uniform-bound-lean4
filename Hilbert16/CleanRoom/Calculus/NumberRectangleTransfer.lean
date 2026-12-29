import Hilbert16.Separation.FringeTransfer
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
/-! # Rectangle transfer with the slope cutoffs displayed and heights below `π`

The closure frontier, the finite rectangles and the slack transfer of the preceding tube rectangles with their slope
cutoffs displayed (`admissibleTubeSlope`), and the component and raw transfer at preceding-fringe targets for every
width `W > π + 1`: the targets above the good contour and collar of a geometry with error at most `1/2` have
`|Im z| Λ < π` (`AngularGeometry.abs_im_mul_rate_lt_pi`), so neither the width nor the angle bound of the strip weight
reads the members' common bound. Source: `03-separation.tex:959–1058`. -/

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- With heights at most `H`, absolute coordinate errors place an entire inward vertical segment
in the rectangle pullback at its real anchor. -/
theorem vertical_segment_subset_precedingTubeRectangle_of_height (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {z : ℂ} {columns : Set ℝ} {X₀ B₁ W ε : ℝ}
    (hcolumn : z.re ∈ columns) (hX₀ : 1 ≤ X₀) (hB₁ : 2 ≤ B₁)
    {H : ℝ} (hH : 0 ≤ H) (hε : 0 ≤ ε) (hεone : ε < 1) (hW : H + ε < W)
    (hrate : 0 < (A.test i).path.rate (previousLevel p hp) z.re)
    (hheight : |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ H)
    (hcoordinates : ∀ w ∈ segment ℝ (z.re : ℂ) z,
      w ∈ B.domain i ∧
      |(B.logarithm i (previousLevel p hp) w).re - X₀| ≤ ε ∧
      |(B.logarithm i (previousLevel p hp) w).im -
        w.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε) :
    segment ℝ (z.re : ℂ) z ⊆ precedingTubeRectangle B i hp columns X₀ B₁ W := by
  intro w hw
  obtain ⟨hre, him⟩ := vertical_segment_bounds hw
  obtain ⟨hdom, hreal, hphase⟩ := hcoordinates w hw
  have hscaled := (mul_le_mul_of_nonneg_right him hrate.le).trans hheight
  have htube : |w.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) w.re := by
    rw [hre]
    apply (lt_div_iff₀ hrate).mpr
    linarith only [hscaled, hW, hε, hH]
  have hbounds := abs_le.mp hreal
  have hright : X₀ + ε < B₁ * X₀ := by
    have hmul := mul_le_mul_of_nonneg_right hB₁ (zero_le_one.trans hX₀)
    nlinarith only [hmul, hX₀, hεone]
  have htriangle := abs_add_le
    ((B.logarithm i (previousLevel p hp) w).im -
      w.im * (A.test i).path.rate (previousLevel p hp) z.re)
    (w.im * (A.test i).path.rate (previousLevel p hp) z.re)
  rw [sub_add_cancel, abs_mul, abs_of_pos hrate] at htriangle
  exact ⟨hdom, by rwa [hre], htube,
    by linarith only [hbounds.1, hεone],
    by linarith only [hbounds.2, hright],
    by linarith only [htriangle, hphase, hscaled, hW]⟩

end Hilbert16.CleanRoom
