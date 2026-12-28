import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.ShiftBound
/-!
# Extractions bounded by a scaled multiple of fixed coefficient bounds, uniformly in the room and value
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/- Proof sketch. As `FlagPresentation.extract_ball_of_bounds` (`OneRateLayers/Pending/ExtractBallOfBounds.lean`; the tail
of `mixedPrefix_ball`, `MixedLayers/PrefixBall.lean`, from `hext` on) applied to `P := B.withRoomValue room hroom v hv`, with
every coefficient bound multiplied by `Λ ≥ 0`. The constants only use the exponents and matches of `B` (shared by every
`withRoomValue`): `hfin := B.matches_finite j hj α`, `K' := max 1 K`, `nν t := ∑ l, |B.exponent t l|`,
`cβ β := ∑ t, β t * nν t`, `c := ∑ β ∈ hfin.toFinset, cβ β`, `M := ∑ β ∈ hfin.toFinset, |Mb β| * K' ^ (∑ t, β t) * exp c`.
Per `β` the summand of `extract_eq_sum` is `≤ Λ |Mb β| K'^{|β|} exp (cβ β (s + 1)) ≤ Λ |Mb β| K'^{|β|} e^c e^{c s}`;
factor `Λ` out (`Finset.mul_sum`). Analyticity: `analyticOnNhd_extract` of `P`, restricted to `U`. -/
/-- For every room and value on the arguments of `B`, the extraction at band `j` and prefix `α` is holomorphic and bounded
by `Λ M exp (c s)` on every set inside its domain where the matching Taylor coefficients of the value at the evaluation
point are bounded by `Λ` times fixed constants, the factors by `K` and the real parts of the scales from node `j` on by
`s + 1`; `M` and `c` depend only on `B`, the band, the prefix, the coefficient constants and `K`.
Source: `08-mixed.tex:438–517,553–570,1138–1225`. -/
theorem FlagPresentation.extract_ball_of_scaled_bounds (B : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (K : ℝ) (Mb : (Fin B.count → ℕ) → ℝ) :
    ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧
      ∀ (room : Set ((Fin B.count → ℂ) × ComplexSpace n)) (hroom : IsOpen room)
        (v : (Fin B.count → ℂ) × ComplexSpace n → ℂ) (hv : AnalyticOnNhd ℂ v room)
        (U : Set (ComplexSpace (n + k))) (s Λ : ℝ), 0 ≤ s → 0 ≤ Λ →
      (∀ x ∈ U, x ∈ (B.withRoomValue room hroom v hv).extractDomain j) →
      (∀ β, B.Matches j hj α β → ∀ x ∈ U, ‖smallTaylorCoeff v (B.pointAt j x) β‖ ≤ Λ * Mb β) →
      (∀ x ∈ U, ∀ t, ‖B.factor t (complexOrdinaryPart x)‖ ≤ K) →
      (∀ x ∈ U, ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s + 1) →
      AnalyticOnNhd ℂ ((B.withRoomValue room hroom v hv).extract j hj α) U ∧
        ∀ x ∈ U, ‖(B.withRoomValue room hroom v hv).extract j hj α x‖ ≤ Λ * M * Real.exp (c * s) := by
  classical
  have hfin := B.matches_finite j hj α
  let K' : ℝ := max 1 K
  let nν : Fin B.count → ℝ := fun t => ∑ l, |B.exponent t l|
  let cβ : (Fin B.count → ℕ) → ℝ := fun β => ∑ t, (β t : ℝ) * nν t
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
  intro room hroom v hv U s Λ hs hΛ hdom hcoeff hfactor hre
  let P := B.withRoomValue room hroom v hv
  constructor
  · exact (P.analyticOnNhd_extract j hj α).mono (fun x hx => hdom x hx)
  · intro x hx
    rw [P.extract_eq_sum j hj α hfin x, hM]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ β ∈ hfin.toFinset,
          Λ * (|Mb β| * K' ^ (∑ t, β t) * Real.exp c) * Real.exp (c * s) := by
        refine Finset.sum_le_sum fun β hβ => ?_
        have hmatch : P.Matches j hj α β := (Set.Finite.mem_toFinset hfin).mp hβ
        have hcoef : ‖smallTaylorCoeff P.value (P.pointAt j x) β‖ ≤ Λ * |Mb β| := by
          exact (hcoeff β hmatch x hx).trans
            (mul_le_mul_of_nonneg_left (le_abs_self (Mb β)) hΛ)
        have hsh : ∀ t, ‖P.shifted j t x‖ ≤
            Real.exp (nν t * (s + 1)) * K' := by
          intro t
          simp only [FlagPresentation.shifted, norm_mul]
          exact mul_le_mul
            (norm_flagShiftFrom_le E j (B.exponent t) x (by linarith)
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
            ≤ (Λ * |Mb β|) *
                (Real.exp (cβ β * (s + 1)) * K' ^ (∑ t, β t)) :=
              mul_le_mul hcoef hprod (norm_nonneg _) (mul_nonneg hΛ (abs_nonneg _))
          _ ≤ (Λ * |Mb β|) *
                (Real.exp c * Real.exp (c * s) * K' ^ (∑ t, β t)) := by
              gcongr
          _ = Λ * (|Mb β| * K' ^ (∑ t, β t) * Real.exp c) * Real.exp (c * s) := by
              ring
      _ = (∑ β ∈ hfin.toFinset,
          Λ * (|Mb β| * K' ^ (∑ t, β t) * Real.exp c)) * Real.exp (c * s) := by
        rw [← Finset.sum_mul]
      _ = Λ * (∑ β ∈ hfin.toFinset,
          |Mb β| * K' ^ (∑ t, β t) * Real.exp c) * Real.exp (c * s) := by
        rw [Finset.mul_sum]

end Hilbert16.OneRateLayers
