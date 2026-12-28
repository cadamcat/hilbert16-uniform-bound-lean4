import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.ShiftBound
/-!
# Extractions bounded on sets where their Taylor coefficients and factors are bounded
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/- Proof sketch (the tail of `mixedPrefix_ball`, `Hilbert16/MixedLayers/PrefixBall.lean`, from `hext` on).
Let `hfin := P.matches_finite j hj α`, `K' := max 1 K`, `nν t := ∑ l, |P.exponent t l|`, `cβ β := ∑ t, β t * nν t`,
`c := ∑ β ∈ hfin.toFinset, cβ β`, `M := ∑ β ∈ hfin.toFinset, |Mb β| * K' ^ (∑ t, β t) * Real.exp c`.
Analyticity: `(P.analyticOnNhd_extract j hj α).mono hdom`. Bound: `P.extract_eq_sum`, `norm_sum_le`; per `β`,
`‖smallTaylorCoeff‖ ≤ |Mb β|` (`hcoef`, `le_abs_self`), `‖P.shifted j t x‖ ≤ exp (nν t * (s + 1)) * K'`
(`norm_flagShiftFrom_le` with `hre`, and `hfac`), product bound as in `hprod` there, and
`exp (cβ β * (s + 1)) ≤ exp c * exp (c * s)` since `cβ β ≤ c` and `0 ≤ s`. -/
/-- The extraction at band `j` and prefix `α` is holomorphic and bounded by `M exp (c s)` on every set inside its
domain where the matching Taylor coefficients of the value at the evaluation point are bounded by fixed constants,
the factors by `K` and the real parts of the scales from node `j` on by `s + 1`; `M` and `c` depend only on the
presentation, the band, the prefix, the coefficient bounds and `K`. Source: `08-mixed.tex:438–517,1138–1225`. -/
theorem FlagPresentation.extract_ball_of_bounds (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (K : ℝ) (Mb : (Fin P.count → ℕ) → ℝ) :
    ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ (U : Set (ComplexSpace (n + k))) (s : ℝ), 0 ≤ s →
      (∀ x ∈ U, x ∈ P.extractDomain j) →
      (∀ β, P.Matches j hj α β → ∀ x ∈ U, ‖smallTaylorCoeff P.value (P.pointAt j x) β‖ ≤ Mb β) →
      (∀ x ∈ U, ∀ t, ‖P.factor t (complexOrdinaryPart x)‖ ≤ K) →
      (∀ x ∈ U, ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s + 1) →
      AnalyticOnNhd ℂ (P.extract j hj α) U ∧ ∀ x ∈ U, ‖P.extract j hj α x‖ ≤ M * Real.exp (c * s) := by
  classical
  have hfin := P.matches_finite j hj α
  let K' : ℝ := max 1 K
  let nν : Fin P.count → ℝ := fun t => ∑ l, |P.exponent t l|
  let cβ : (Fin P.count → ℕ) → ℝ := fun β => ∑ t, (β t : ℝ) * nν t
  let c : ℝ := ∑ β ∈ hfin.toFinset, cβ β
  set M : ℝ := ∑ β ∈ hfin.toFinset,
    |Mb β| * K' ^ (∑ t, β t) * Real.exp c with hM
  have hK' : 1 ≤ K' := le_max_left _ _
  have hnν0 : ∀ t, 0 ≤ nν t := fun t =>
    Finset.sum_nonneg fun l _ => abs_nonneg _
  have hcβ0 : ∀ β, 0 ≤ cβ β := fun β =>
    Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hnν0 t)
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun β _ => hcβ0 β
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun β _ => by positivity
  refine ⟨M, c, hM0, hc0, ?_⟩
  intro U s hs hdom hcoeff hfactor hre
  constructor
  · exact (P.analyticOnNhd_extract j hj α).mono (fun x hx => hdom x hx)
  · intro x hx
    rw [P.extract_eq_sum j hj α hfin x, hM, Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun β hβ => ?_
    have hmatch : P.Matches j hj α β := (Set.Finite.mem_toFinset hfin).mp hβ
    have hcoef : ‖smallTaylorCoeff P.value (P.pointAt j x) β‖ ≤ |Mb β| :=
      (hcoeff β hmatch x hx).trans (le_abs_self _)
    have hsh : ∀ t, ‖P.shifted j t x‖ ≤
        Real.exp (nν t * (s + 1)) * K' := by
      intro t
      simp only [FlagPresentation.shifted, norm_mul]
      exact mul_le_mul
        (norm_flagShiftFrom_le E j (P.exponent t) x (by linarith)
          (fun l hl => hre x hx l hl))
        ((hfactor x hx t).trans (le_max_right _ _))
        (norm_nonneg _) (Real.exp_pos _).le
    have hprod : ‖∏ t, P.shifted j t x ^ β t‖ ≤
        Real.exp (cβ β * (s + 1)) * K' ^ (∑ t, β t) := by
      rw [norm_prod]
      have hprodEq : ∏ t, (Real.exp (nν t * (s + 1)) * K') ^ β t =
          Real.exp (cβ β * (s + 1)) * K' ^ (∑ t, β t) := by
        rw [Finset.prod_congr rfl (fun t _ => mul_pow (Real.exp (nν t * (s + 1))) K' (β t)),
          Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_congr rfl (fun t _ => (Real.exp_nat_mul (nν t * (s + 1)) (β t)).symm),
            ← Real.exp_sum]
          congr 1
          show ∑ t, (β t : ℝ) * (nν t * (s + 1)) =
            (∑ t, (β t : ℝ) * nν t) * (s + 1)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
        · exact Finset.prod_pow_eq_pow_sum _ _ _
      calc ∏ t, ‖P.shifted j t x ^ β t‖
          ≤ ∏ t, (Real.exp (nν t * (s + 1)) * K') ^ β t := by
            refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
        _ = Real.exp (cβ β * (s + 1)) * K' ^ (∑ t, β t) := hprodEq
    have hcβc : cβ β ≤ c :=
      Finset.single_le_sum (fun β _ => hcβ0 β) hβ
    have hexpc : Real.exp (cβ β * (s + 1)) ≤ Real.exp c * Real.exp (c * s) := by
      calc Real.exp (cβ β * (s + 1)) ≤ Real.exp (c * (s + 1)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcβc (by linarith))
        _ = Real.exp c * Real.exp (c * s) := by
            rw [← Real.exp_add]
            congr 1
            ring
    rw [norm_mul]
    calc ‖smallTaylorCoeff P.value (P.pointAt j x) β‖ *
          ‖∏ t, P.shifted j t x ^ β t‖
        ≤ |Mb β| * (Real.exp (cβ β * (s + 1)) * K' ^ (∑ t, β t)) :=
          mul_le_mul hcoef hprod (norm_nonneg _) (abs_nonneg _)
      _ ≤ |Mb β| * (Real.exp c * Real.exp (c * s) * K' ^ (∑ t, β t)) := by
          gcongr
      _ = |Mb β| * K' ^ (∑ t, β t) * Real.exp c * Real.exp (c * s) := by ring

end Hilbert16.OneRateLayers
