import Hilbert16.AdditiveA.Pending.PrefixBallCauchy
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.MatchesFinite
/-! # A pointwise bound of a parameterized extraction from a polydisc bound -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The elementary comparison behind the polydisc bound: a Cauchy coefficient bound `B (N+1)^N / ρ^N`
times `W^N` is at most `B ((Q+1)(W/ρ+1))^Q` when `N ≤ Q`. -/
private theorem paramTerm_bound_aux {B ρ W : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hW : 0 ≤ W)
    {N Q : ℕ} (hNQ : N ≤ Q) :
    B * ((N : ℝ) + 1) ^ N / ρ ^ N * W ^ N ≤ B * ((((Q : ℕ) : ℝ) + 1) * (W / ρ + 1)) ^ Q := by
  have hw : 0 ≤ W / ρ := div_nonneg hW hρ.le
  have heq : B * ((N : ℝ) + 1) ^ N / ρ ^ N * W ^ N = B * (((N : ℝ) + 1) * (W / ρ)) ^ N := by
    rw [mul_pow, div_pow]
    ring
  have hNQR : (N : ℝ) ≤ ((Q : ℕ) : ℝ) := Nat.cast_le.mpr hNQ
  have hQ0 : (0 : ℝ) ≤ ((Q : ℕ) : ℝ) := Nat.cast_nonneg Q
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hb1 : 0 ≤ ((N : ℝ) + 1) * (W / ρ) := mul_nonneg (by linarith) hw
  have hle : ((N : ℝ) + 1) * (W / ρ) ≤ (((Q : ℕ) : ℝ) + 1) * (W / ρ + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hNQR hw]
  have hge : 1 ≤ (((Q : ℕ) : ℝ) + 1) * (W / ρ + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ hB
  exact (pow_le_pow_left₀ hb1 hle N).trans (pow_le_pow_right₀ hge hNQ)

/-- A kernel holomorphic and bounded by `B` on the polydisc of radius `ρ` in the early slots of band `j` about the
evaluation point (parameter slot zero) has its extraction at `x` bounded by
`#matches · B · ((matchDegree + 1) (W/ρ + 1))^matchDegree` when the shifted arguments are at most `W`.

Proof sketch: `paramExtract` (`PrefixShifts.lean:1943`) is `Σ_{β ∈ matchingFinset} smallTaylorCoeffParam f pt β ·
∏ shifted^β`. Matching `β` vanish off the early slots (`FlagPresentation.Matches`), so
`norm_smallTaylorCoeffParam_le` (`Pending/PrefixBallCauchy.lean:178`, `early := P.Early j`) gives
`‖coeff_β‖ ≤ B (|β|+1)^{|β|} / ρ^{|β|}`, and `‖∏ shifted^β‖ ≤ W^{|β|}`. With `|β| ≤ matchDegree`
(`FlagPresentation.matchDegree`, `OneRateLayers/Pending/FlagTransition.lean:58`, `Finset.le_sup` on
`(P.matches_finite j hj α).toFinset`, which has the members of `matchingFinset` by `mem_matchingFinset_iff`) and
base `(|β|+1) W/ρ ≤ (matchDegree + 1)(W/ρ + 1)`, `≥ 1`, each term is at most `B ((Q+1)(W/ρ+1))^Q`; sum with
`norm_sum_le`, `Finset.sum_le_card_nsmul`. Source: `07-regular.tex:478–509`. -/
theorem norm_paramExtract_le_of_polydisc {E : FlagChartExtension D} (P : FlagPresentation E) (hp : 0 < P.count)
    (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x : ComplexSpace (n + k)) {ρ B W : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hf : ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early j u → v u = 0) → ‖v‖ ≤ ρ →
      AnalyticAt ℂ f ((P.pointAt j x).1 + v, ((0 : ℂ), complexOrdinaryPart x)) ∧
        ‖f ((P.pointAt j x).1 + v, ((0 : ℂ), complexOrdinaryPart x))‖ ≤ B)
    (hsh : ∀ u, ‖P.shifted j u x‖ ≤ W) :
    ‖paramExtract P f (fun _ => 0) j hj α x‖ ≤
      ((matchingFinset P j hj α).card : ℝ) * B *
        ((((P.matchDegree j hj α : ℕ) : ℝ) + 1) * (W / ρ + 1)) ^ (P.matchDegree j hj α) := by
  classical
  have hterm : ∀ β ∈ matchingFinset P j hj α,
      ‖smallTaylorCoeffParam f ((P.pointAt j x).1, ((0 : ℂ), complexOrdinaryPart x)) β *
          ∏ t, P.shifted j t x ^ β t‖ ≤
        B * ((((P.matchDegree j hj α : ℕ) : ℝ) + 1) * (W / ρ + 1)) ^ (P.matchDegree j hj α) := by
    intro β hβ
    have hM : P.Matches j hj α β := (mem_matchingFinset_iff P j hj α hp β).mp hβ
    have hc := norm_smallTaylorCoeffParam_le f ((P.pointAt j x).1, ((0 : ℂ), complexOrdinaryPart x))
      (P.Early j) hρ (fun v hv hvr => (hf v hv hvr).1) (fun v hv hvr => (hf v hv hvr).2) β hM.1
    have hprod : ‖∏ t, P.shifted j t x ^ β t‖ ≤ W ^ (∑ t, β t) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
    have hdeg : ∑ t, β t ≤ P.matchDegree j hj α :=
      Finset.le_sup (f := fun β : Fin P.count → ℕ => ∑ t, β t)
        ((Set.Finite.mem_toFinset (P.matches_finite j hj α)).mpr hM)
    have hkR : (∑ t, (β t : ℝ)) = ((∑ t, β t : ℕ) : ℝ) := by simp [Nat.cast_sum]
    rw [hkR] at hc
    rw [norm_mul]
    exact (mul_le_mul hc hprod (norm_nonneg _)
      (div_nonneg (mul_nonneg hB (pow_nonneg (by positivity) _)) (pow_nonneg hρ.le _))).trans
      (paramTerm_bound_aux hρ hB hW hdeg)
  have hsum : ‖paramExtract P f (fun _ => 0) j hj α x‖ ≤
      ∑ β ∈ matchingFinset P j hj α,
        B * ((((P.matchDegree j hj α : ℕ) : ℝ) + 1) * (W / ρ + 1)) ^ (P.matchDegree j hj α) := by
    unfold paramExtract
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end Hilbert16.AdditiveA
