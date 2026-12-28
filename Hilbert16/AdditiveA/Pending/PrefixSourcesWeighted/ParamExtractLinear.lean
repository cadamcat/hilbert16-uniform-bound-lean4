import Hilbert16.AdditiveA.Pending.PrefixBallCauchy
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Linear bounds and differences of extracted functions -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Exponential factors of a scaled coefficient bound cancel, leaving `(Y / ε) ^ d` and the
exponential of the total order. -/
private lemma paramExtract_scale_identity (M E D ε Y : ℝ) (d : ℕ) (hE : E ≠ 0) (hε : ε ≠ 0) :
    M * E * D / (ε * E⁻¹) ^ d * (Y * E) ^ d = M * (D * (Y / ε) ^ d) * E ^ (2 * d + 1) := by
  have hX : E ^ d ≠ 0 := pow_ne_zero _ hE
  have hZ : ε ^ d ≠ 0 := pow_ne_zero _ hε
  rw [mul_pow, mul_pow, div_pow, inv_pow, show E ^ (2 * d + 1) = E * (E ^ d) ^ 2 by ring]
  field_simp

/-- The bound of `paramExtract_localBall_bound` is linear in the bound of the function on the moving
polydiscs.

Proof sketch. As in the proof of `paramExtract_localBall_bound` (`PrefixWeightedScale.lean:187`) with
`a β := ((degree β : ℝ) + 1) ^ degree β * (Y / ε) ^ degree β` (the factor `M` removed), `K := ∑ β ∈ S, a β`
(no `max 1`) and the same `C := (2 Q + 1) c`; `norm_smallTaylorCoeffParam_le` gives the factor `M e^{ct}` of
each coefficient, so the final sum is `M * K * e^{Ct}`. The constants do not depend on `M`, which is
quantified after them.
Source: `06-additive.tex:1209–1300`; `07-regular.tex:478–509,528–557`. -/
theorem paramExtract_localBall_bound_linear {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (ρ ε Y c : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) (hY : 1 ≤ Y) (hc : 0 ≤ c) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
      ∀ (M : ℝ), 0 ≤ M →
      ∀ (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
        (g : ComplexSpace (n + k) → ℂ) (t : ℝ) (x₀ : ComplexSpace (n + k)), 0 ≤ t →
        (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
          complexOrdinaryPart x ∈ P.ordinaryDomain ∧ AnalyticAt ℂ g x) →
        (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
          ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early j u → v u = 0) →
            ‖v‖ ≤ ε * Real.exp (-(c * t)) →
            AnalyticAt ℂ f ((P.pointAt j x).1 + v, (g x, complexOrdinaryPart x)) ∧
              ‖f ((P.pointAt j x).1 + v, (g x, complexOrdinaryPart x))‖ ≤ M * Real.exp (c * t)) →
        (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))), ∀ u,
          ‖P.shifted j u x‖ ≤ Y * Real.exp (c * t)) →
        ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
          ‖paramExtract P f g j hj α x‖ ≤ K * M * Real.exp (C * t) := by
  classical
  let S := matchingFinset P j hj α
  let degree (β : Fin P.count → ℕ) : ℕ := ∑ u, β u
  let Q : ℕ := S.sup degree
  let a (β : Fin P.count → ℕ) : ℝ :=
    ((degree β : ℝ) + 1) ^ degree β * (Y / ε) ^ degree β
  let K : ℝ := ∑ β ∈ S, a β
  let C : ℝ := (2 * (Q : ℝ) + 1) * c
  have ha : ∀ β, 0 ≤ a β := by intro β; dsimp [a]; positivity
  refine ⟨K, C, Finset.sum_nonneg fun β _ => ha β, by dsimp [C]; positivity, ?_⟩
  intro M hM f g t x₀ ht hlocal hpoly hshift x hx
  have hδ : 0 < ε * Real.exp (-(c * t)) := mul_pos hε (Real.exp_pos _)
  unfold paramExtract
  change ‖∑ β ∈ S, _‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ β ∈ S,
      ‖smallTaylorCoeffParam f ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) β *
        ∏ u, P.shifted j u x ^ β u‖ ≤ M * a β * Real.exp (C * t) := by
    intro β hβ
    have hmatch : P.Matches j hj α β := (Finset.mem_filter.mp hβ).2
    have hcoef := norm_smallTaylorCoeffParam_le f
      ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) (P.Early j) hδ
      (fun v hv hvδ => (hpoly x hx v hv hvδ).1)
      (fun v hv hvδ => (hpoly x hx v hv hvδ).2) β hmatch.1
    have hprod : ‖∏ u, P.shifted j u x ^ β u‖ ≤
        (Y * Real.exp (c * t)) ^ degree β := by
      rw [norm_prod]
      calc
        _ = ∏ u, ‖P.shifted j u x‖ ^ β u := by simp only [norm_pow]
        _ ≤ ∏ u, (Y * Real.exp (c * t)) ^ β u :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun u _ => pow_le_pow_left₀ (norm_nonneg _) (hshift x hx u) _)
        _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
    have hnorm : ‖smallTaylorCoeffParam f
        ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) β *
          ∏ u, P.shifted j u x ^ β u‖ ≤
        M * Real.exp (c * t) * ((degree β : ℝ) + 1) ^ degree β /
          (ε * Real.exp (-(c * t))) ^ degree β *
          (Y * Real.exp (c * t)) ^ degree β := by
      rw [norm_mul]
      convert mul_le_mul hcoef hprod (norm_nonneg _) (by positivity) using 1 <;>
        simp only [degree, Nat.cast_sum]
    have heq : M * Real.exp (c * t) * ((degree β : ℝ) + 1) ^ degree β /
          (ε * Real.exp (-(c * t))) ^ degree β *
          (Y * Real.exp (c * t)) ^ degree β =
        M * a β * Real.exp (((2 * (degree β : ℝ) + 1) * c) * t) := by
      have hE : Real.exp (((2 * (degree β : ℝ) + 1) * c) * t) =
          Real.exp (c * t) ^ (2 * degree β + 1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hE0 : Real.exp (c * t) ≠ 0 := (Real.exp_pos _).ne'
      have hε0 : ε ≠ 0 := hε.ne'
      rw [hE, Real.exp_neg]
      dsimp only [a]
      exact paramExtract_scale_identity M (Real.exp (c * t))
        (((degree β : ℝ) + 1) ^ degree β) ε Y (degree β) hE0 hε0
    have hdeg : degree β ≤ Q := Finset.le_sup (f := degree) hβ
    have hexp : Real.exp (((2 * (degree β : ℝ) + 1) * c) * t) ≤ Real.exp (C * t) := by
      apply Real.exp_le_exp.mpr
      dsimp [C]
      gcongr
    exact hnorm.trans (heq.trans_le (mul_le_mul_of_nonneg_left hexp (mul_nonneg hM (ha β))))
  calc
    _ ≤ ∑ β ∈ S, M * a β * Real.exp (C * t) := Finset.sum_le_sum hterm
    _ = (M * ∑ β ∈ S, a β) * Real.exp (C * t) := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = (∑ β ∈ S, a β) * M * Real.exp (C * t) := by ring
    _ = K * M * Real.exp (C * t) := rfl

end Hilbert16.AdditiveA
