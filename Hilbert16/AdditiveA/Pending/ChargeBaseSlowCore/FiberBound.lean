import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
/-! # Bounds of the formal fiber change -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The formal fiber coefficients are Gevrey bounded on the formal room and the fiber disk, and the one of order
`0` is the identity.
Proof sketch: `fiber_expansion j x u`: `fiberCoefficient j (x, u) = graph_j x + [j = 0] u + ∑_m A_{m+2,j} x u^{m+2}`
(`HasSum.unique` / `HasSum.tsum_eq`). Bound: `‖graph_j x‖ ≤ (A.formal.constant 1 (fun _ => .graph))^{j+1} j!` (`gevrey`),
`‖∑_m A_{m+2,j} u^{m+2}‖ ≤ ∑_m fiberMajorant j m fiberRadius^{m+2} ≤ fiberConstant^{j+1} j!` (`fiber_majorizes`,
`fiber_summable`, `fiber_gevrey`, `‖u‖ < fiberRadius`), `‖u‖ < fiberRadius`; take
`C := 1 + constant + fiberConstant + fiberRadius`. Order `0`: `leading_graph`, `leading_fiber` make the graph term and every
series term `0`. Source: `06-additive.tex:285–294,416–473`. -/
theorem exists_fiberCoefficient_bound {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    (A : AdditiveASlowCoefficientLibrary L) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (j : ℕ) (X : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ),
        X ∈ formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius →
        ‖u‖ < A.formal.fiberRadius →
          ‖A.formal.fiberCoefficient j (X, u)‖ ≤ C ^ (j + 1) * (j.factorial : ℝ) ∧
            A.formal.fiberCoefficient 0 (X, u) = u := by
  let graphConstant := A.formal.constant 1 (fun _ : Fin 1 => AdditiveASlowEntry.graph)
  let B := 1 + graphConstant + A.formal.fiberConstant + A.formal.fiberRadius
  let C := 4 * B
  have hgraphConstant : 0 < graphConstant := A.formal.constant_positive 1 _
  have hfiberConstant : 0 < A.formal.fiberConstant := A.formal.fiberConstant_positive
  have hfiberRadius : 0 < A.formal.fiberRadius := A.formal.fiberRadius_positive
  have hB1 : 1 ≤ B := by
    dsimp [B]
    linarith [hgraphConstant, hfiberConstant, hfiberRadius]
  have hBg : graphConstant ≤ B := by
    dsimp [B]
    linarith [hfiberConstant, hfiberRadius]
  have hBf : A.formal.fiberConstant ≤ B := by
    dsimp [B]
    linarith [hgraphConstant, hfiberRadius]
  have hBr : A.formal.fiberRadius ≤ B := by
    dsimp [B]
    linarith [hgraphConstant, hfiberConstant]
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [hB1]
  refine ⟨C, hC, ?_⟩
  intro j X u hX hu
  rcases hX with ⟨hXρ, hXη⟩
  have hgraph := A.formal.gevrey 1 (fun _ : Fin 1 => AdditiveASlowEntry.graph)
    0 j X hXρ hXη
  have hgraph_bound :
      ‖A.formal.coefficient .graph j X‖ ≤ graphConstant ^ (j + 1) * (j.factorial : ℝ) := by
    simpa [graphConstant] using hgraph
  let tailTerm : ℕ → ℂ := fun m =>
    A.formal.coefficient (.fiber (m + 2) (by omega)) j X * u ^ (m + 2)
  have htail : HasSum tailTerm
      (A.formal.fiberCoefficient j (X, u) - A.formal.coefficient .graph j X -
        if j = 0 then u else 0) := by
    simpa only [tailTerm] using A.formal.fiber_expansion j X u hXρ hXη hu
  have hterm_bound : ∀ m, ‖tailTerm m‖ ≤
      A.formal.fiberMajorant j m * A.formal.fiberRadius ^ (m + 2) := by
    intro m
    have hcoeff := A.formal.fiber_majorizes j m X hXρ hXη
    calc
      ‖tailTerm m‖ =
          ‖A.formal.coefficient (.fiber (m + 2) (by omega)) j X‖ * ‖u‖ ^ (m + 2) := by
        simp [tailTerm, norm_mul, norm_pow]
      _ ≤ A.formal.fiberMajorant j m * ‖u‖ ^ (m + 2) :=
        mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (norm_nonneg _) _)
      _ ≤ A.formal.fiberMajorant j m * A.formal.fiberRadius ^ (m + 2) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hu.le _)
          (A.formal.fiberMajorant_nonnegative j m)
  have hmajorant_sum := A.formal.fiber_summable j
  have htail_norm_sum : Summable (fun m => ‖tailTerm m‖) :=
    hmajorant_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bound
  have htail_bound :
      ‖A.formal.fiberCoefficient j (X, u) - A.formal.coefficient .graph j X -
          (if j = 0 then u else 0)‖ ≤
        A.formal.fiberConstant ^ (j + 1) * (j.factorial : ℝ) := by
    calc
      ‖A.formal.fiberCoefficient j (X, u) - A.formal.coefficient .graph j X -
          (if j = 0 then u else 0)‖ = ‖∑' m, tailTerm m‖ := by
        rw [← htail.tsum_eq]
      _ ≤ ∑' m, ‖tailTerm m‖ := norm_tsum_le_tsum_norm htail_norm_sum
      _ ≤ ∑' m, A.formal.fiberMajorant j m * A.formal.fiberRadius ^ (m + 2) :=
        htail_norm_sum.tsum_le_tsum hterm_bound hmajorant_sum
      _ ≤ A.formal.fiberConstant ^ (j + 1) * (j.factorial : ℝ) :=
        A.formal.fiber_gevrey j
  have hlinear_bound : ‖(if j = 0 then u else 0 : ℂ)‖ ≤
      B ^ (j + 1) * (j.factorial : ℝ) := by
    by_cases hj : j = 0
    · subst j
      have huB : ‖u‖ ≤ B := hu.le.trans hBr
      simpa [B] using huB
    · simp [hj]
      positivity
  have hfac : 0 ≤ (j.factorial : ℝ) := by positivity
  have hpowB : 0 ≤ B ^ (j + 1) := by positivity
  have hgraph_pow : graphConstant ^ (j + 1) ≤ B ^ (j + 1) :=
    pow_le_pow_left₀ (le_of_lt hgraphConstant) hBg _
  have hfiber_pow : A.formal.fiberConstant ^ (j + 1) ≤ B ^ (j + 1) :=
    pow_le_pow_left₀ (le_of_lt hfiberConstant) hBf _
  have hfour : (4 : ℝ) ≤ 4 ^ (j + 1) := by
    calc
      (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hthree : 3 * B ^ (j + 1) * (j.factorial : ℝ) ≤
      (4 * B) ^ (j + 1) * (j.factorial : ℝ) := by
    rw [mul_pow]
    have hscale : 3 * B ^ (j + 1) ≤ 4 ^ (j + 1) * B ^ (j + 1) := by
      nlinarith [hfour, hpowB]
    exact mul_le_mul_of_nonneg_right hscale hfac
  have hbound : ‖A.formal.fiberCoefficient j (X, u)‖ ≤
      C ^ (j + 1) * (j.factorial : ℝ) := by
    have hdecomp : A.formal.fiberCoefficient j (X, u) =
        (A.formal.coefficient .graph j X + (if j = 0 then u else 0)) +
          (A.formal.fiberCoefficient j (X, u) - A.formal.coefficient .graph j X -
            (if j = 0 then u else 0)) := by
      ring
    calc
      ‖A.formal.fiberCoefficient j (X, u)‖ =
          ‖(A.formal.coefficient .graph j X + (if j = 0 then u else 0)) +
            (A.formal.fiberCoefficient j (X, u) - A.formal.coefficient .graph j X -
              (if j = 0 then u else 0))‖ := by rw [← hdecomp]
      _ ≤ ‖A.formal.coefficient .graph j X + (if j = 0 then u else 0)‖ +
          ‖A.formal.fiberCoefficient j (X, u) - A.formal.coefficient .graph j X -
            (if j = 0 then u else 0)‖ := norm_add_le _ _
      _ ≤ ‖A.formal.coefficient .graph j X‖ + ‖(if j = 0 then u else 0 : ℂ)‖ +
          ‖A.formal.fiberCoefficient j (X, u) - A.formal.coefficient .graph j X -
            (if j = 0 then u else 0)‖ := by
        exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ graphConstant ^ (j + 1) * (j.factorial : ℝ) +
          B ^ (j + 1) * (j.factorial : ℝ) +
          A.formal.fiberConstant ^ (j + 1) * (j.factorial : ℝ) := by
        exact add_le_add (add_le_add hgraph_bound hlinear_bound) htail_bound
      _ ≤ 3 * B ^ (j + 1) * (j.factorial : ℝ) := by
        have hg : graphConstant ^ (j + 1) * (j.factorial : ℝ) ≤
            B ^ (j + 1) * (j.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hgraph_pow hfac
        have hf : A.formal.fiberConstant ^ (j + 1) * (j.factorial : ℝ) ≤
            B ^ (j + 1) * (j.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hfiber_pow hfac
        nlinarith
      _ ≤ C ^ (j + 1) * (j.factorial : ℝ) := by
        simpa [C] using hthree
  have hzero : A.formal.fiberCoefficient 0 (X, u) = u := by
    let zeroTerm : ℕ → ℂ := fun m =>
      A.formal.coefficient (.fiber (m + 2) (by omega)) 0 X * u ^ (m + 2)
    have hzeroTerm : zeroTerm = fun _ => 0 := by
      funext m
      simp [zeroTerm, A.formal.leading_fiber (m + 2) (by omega) X]
    have hsum0 := A.formal.fiber_expansion 0 X u hXρ hXη hu
    have hval := hsum0.tsum_eq
    change (∑' m : ℕ, zeroTerm m) =
      A.formal.fiberCoefficient 0 (X, u) - A.formal.coefficient .graph 0 X -
        (if (0 : ℕ) = 0 then u else 0) at hval
    rw [hzeroTerm, tsum_zero] at hval
    have hval' : A.formal.fiberCoefficient 0 (X, u) - u = 0 := by
      simpa [A.formal.leading_graph] using hval.symm
    exact sub_eq_zero.mp hval'
  exact ⟨hbound, hzero⟩

end Hilbert16.AdditiveA
