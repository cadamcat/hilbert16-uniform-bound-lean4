import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.ChartRoomContinuation.InitialVerticalTaylor
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.Uniform
import Hilbert16.FlagPaths.VertCalc
/-! # The common angular errors on the selected chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The selected chart's second vertical jets give a common angular
error for logarithms, their gaps, and the two vertical directional
derivatives. The exponential floor is the last free logarithm.
Source: `02-flags.tex:366–424` and `04-calculus.tex:46–57`. -/
theorem initialVerticalAngular_errors_exists {C : ℝ} (cap : 0 ≤ C) (power : ℕ) :
    ∃ ω : VanishingModulus,
      ∀ {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (D : BandDetermination P)
        (u J M : ℝ) (p : ℕ) (fraction : Fin m → ℝ),
        InitialVerticalJetColumn P D u J M p fraction →
        (∀ i, 1 ≤ P.referenceLog i u) →
        (∀ i l, i < l → 1 ≤ P.referenceLog i u - P.referenceLog l u ∧
          (P.referenceLog i u - P.referenceLog l u) / 2 ≤ P.rate i u - P.rate l u) →
        let L := fun i => initialVerticalLog D i u
        let U := fun i => initialVerticalSegment P i u
        (∀ i, VJ 2 (C * P.referenceLog i u * plog power (P.referenceLog i u)) (L i) (U i)) →
        (∀ i l, i < l → VJ 2 (C * (P.referenceLog i u - P.referenceLog l u) *
          plog power (P.referenceLog i u - P.referenceLog l u)) (fun w => L i w - L l w) (U i)) →
        ∀ i w, w ∈ U i →
          let z := (u : ℂ) + Complex.I * w
          |(L i w).re - P.referenceLog i u| ≤ ω.value u ∧
          |(L i w).im - w * P.rate i u| ≤ ω.value u * |w| * P.rate i u ∧
          |fderiv ℝ (fun ζ => (D.logarithm i ζ).im) z Complex.I - P.rate i u| ≤ ω.value u * P.rate i u ∧
          |fderiv ℝ (fun ζ => (D.logarithm i ζ).re) z Complex.I| ≤ ω.value u * P.rate i u ∧
          ∀ l, i < l →
            |(L i w - L l w).im - w * (P.rate i u - P.rate l u)| ≤
              ω.value u * |w| * (P.rate i u - P.rate l u) := by
  obtain ⟨error, node⟩ := initialVerticalTaylor_exists cap (by norm_num : (0 : ℝ) ≤ 4) power 2 le_rfl
  obtain ⟨gapError, gap⟩ := initialVerticalGapTaylor_exists cap (by norm_num : (0 : ℝ) ≤ 4) power 2 le_rfl
  let ω : VanishingModulus := {
    value := fun u => error.value u + gapError.value u
    nonnegative := fun u => add_nonneg (error.nonnegative u) (gapError.nonnegative u)
    tends_zero := by simpa using error.tends_zero.add gapError.tends_zero }
  refine ⟨ω, ?_⟩
  intro m k F P D u J M p fraction column nodes gaps L U nodeJets gapJets i w hw z
  have large : Real.exp u ≤ P.referenceLog i u := by
    rw [← P.smallest_log u column.past]
    have last : i ≤ P.smallestNode := Fin.le_def.mpr (by have := i.isLt; have := P.smallest_last; omega)
    rcases last.eq_or_lt with same | after
    · rw [same]
    · linarith only [(gaps i P.smallestNode after).1]
  have ΛPositive (l : Fin m) : 0 < P.rate l u := by linarith only [column.rates l, nodes l]
  have angle : |w| * P.rate i u ≤ 4 :=
    (le_div_iff₀ (ΛPositive i)).mp (abs_lt.mpr hw).le
  obtain ⟨re, im, derivativeError⟩ := node (u := u) hw (column.smooth i i) (nodeJets i)
    (column.atZero i).1 (column.atZero i).2 (nodes i) large (column.rates i) angle
  have nodeLe : error.value u ≤ ω.value u := le_add_of_nonneg_right (gapError.nonnegative u)
  have derivativeBound := derivativeError.trans (mul_le_mul_of_nonneg_right nodeLe (ΛPositive i).le)
  have zRe : z.re = u := by simp [z]
  have zIm : z.im = w := by simp [z]
  have mem := (column.inside i w hw).1
  have diff : DifferentiableAt ℝ (D.logarithm i) z :=
    (((D.logarithm_smooth i).differentiableOn (by simp)) z mem).differentiableAt
      (D.domain_open.mem_nhds mem)
  have imBound := Complex.abs_im_le_norm (deriv (L i) w - Complex.I * (P.rate i u : ℂ))
  have reBound := Complex.abs_re_le_norm (deriv (L i) w - Complex.I * (P.rate i u : ℂ))
  refine ⟨re.trans nodeLe, im.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right nodeLe (abs_nonneg _)) (ΛPositive i).le), ?_, ?_, ?_⟩
  · rw [fderiv_im_I diff, zRe, zIm]
    exact (by simpa [L] using imBound :
      |(deriv (L i) w).im - P.rate i u| ≤ _).trans derivativeBound
  · rw [fderiv_re_I diff, zRe, zIm]
    exact (by simpa [L] using reBound : |(deriv (L i) w).re| ≤ _).trans derivativeBound
  · intro l after
    have zeroMem : (0 : ℝ) ∈ U i := by
      change (0 : ℝ) ∈ Ioo (-(4 / P.rate i u)) (4 / P.rate i u)
      have radiusPositive := div_pos (by norm_num : (0 : ℝ) < 4) (ΛPositive i)
      exact ⟨neg_lt_zero.mpr radiusPositive, radiusPositive⟩
    have differentiable (j : Fin m) : DifferentiableAt ℝ (L j) 0 :=
      ((column.smooth i j).contDiffAt isOpen_Ioo zeroMem 1).differentiableAt (by simp)
    have value : L i 0 - L l 0 = ((P.referenceLog i u - P.referenceLog l u : ℝ) : ℂ) := by
      change initialVerticalLog D i u 0 - initialVerticalLog D l u 0 = _
      rw [(column.atZero i).1, (column.atZero l).1, Complex.ofReal_sub]
    have speed : deriv (fun v => L i v - L l v) 0 =
        Complex.I * ((P.rate i u - P.rate l u : ℝ) : ℂ) := by
      change deriv (L i - L l) 0 = _
      rw [deriv_sub (differentiable i) (differentiable l)]
      change deriv (initialVerticalLog D i u) 0 - deriv (initialVerticalLog D l u) 0 = _
      rw [(column.atZero i).2, (column.atZero l).2, Complex.ofReal_sub, mul_sub]
    have ⟨gapOne, gapRate⟩ := gaps i l after
    have smaller : P.referenceLog i u - P.referenceLog l u ≤ P.referenceLog i u := by linarith only [nodes l]
    have bound := gap hw ((column.smooth i i).sub (column.smooth i l)) (gapJets i l after)
      value speed gapOne smaller large (column.rates i) gapRate angle
    have gapLe : gapError.value u ≤ ω.value u := le_add_of_nonneg_left (error.nonnegative u)
    have rateNonnegative : 0 ≤ P.rate i u - P.rate l u := by linarith only [gapOne, gapRate]
    exact bound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right gapLe (abs_nonneg _)) rateNonnegative)

#print axioms initialVerticalAngular_errors_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
