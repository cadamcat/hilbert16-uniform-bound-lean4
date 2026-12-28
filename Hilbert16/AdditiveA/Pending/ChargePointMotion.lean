import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
/-!
# The additive passage point moves little on small balls around a test input
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem additive_flagScaleStep_iterate_stable (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ r : ℕ, ∀ i : Fin m, m - r ≤ i.val →
      (flagScaleStep F B X)^[r + 1] 0 i = (flagScaleStep F B X)^[r] 0 i := by
  intro r
  induction r with
  | zero =>
      intro i hi
      omega
  | succ r ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[r + 1 + 1] 0) i = T (T^[r + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (r + 1) 0) i
      have hright : (T^[r + 1] 0) i = T (T^[r] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T r 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[r + 1] 0) i = flagScaleStep F B X (T^[r] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro q _
        by_cases hqi : q ≤ i
        · have hzero := F.triangular i q hqi
          simp [hzero]
        · have hiq : i < q := lt_of_not_ge hqi
          have hq : m - r ≤ q.val := by
            have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
            omega
          rw [ih q hq]

private theorem additive_flagScaleVector_fixed (B : ComplexSpace m) (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  have hstable : ∀ i : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 i = (flagScaleStep F B X)^[m] 0 i := by
    intro i
    exact additive_flagScaleStep_iterate_stable (F := F) B X m i (by omega)
  funext i
  simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable i

private theorem additive_flagScaleVector_dependent (B : ComplexSpace m) (X : ComplexSpace k)
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ q, (F.coefficient i q : ℂ) * flagScaleVector F B X q + B i) := by
  have h := congrFun (additive_flagScaleVector_fixed (F := F) B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem additive_flagScaleVector_free (B : ComplexSpace m) (X : ComplexSpace k)
    {i : Fin m} (hi : i ∈ Set.range F.freeNode) :
    flagScaleVector F B X i = X (Classical.choose hi) := by
  have h := congrFun (additive_flagScaleVector_fixed (F := F) B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem additive_flagScaleVector_perturb (j : Fin m)
    {B B' : ComplexSpace m} {X X' : ComplexSpace k} {W ε : ℝ}
    (hW : 1 ≤ W) (hε : 0 ≤ ε)
    (hZ : ∀ i, j ≤ i → ‖flagScaleVector F B X i‖ ≤ W)
    (hB : ∀ i, ‖B' i - B i‖ ≤ ε)
    (hX : ∀ t, j ≤ F.freeNode t → ‖X' t - X t‖ ≤ ε)
    (hsmall : ε * (4 * (1 + ∑ i, ∑ q, |F.coefficient i q|) * W) ^ m ≤ 1) :
    ∀ i, j ≤ i →
      ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤
        ε * (4 * (1 + ∑ i, ∑ q, |F.coefficient i q|) * W) ^ m := by
  classical
  let Sc : ℝ := ∑ i, ∑ q, |F.coefficient i q|
  let Q : ℝ := 4 * (1 + Sc) * W
  have hSc : 0 ≤ Sc := by positivity
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [hW, hSc]
  have hQSc : 1 + Sc ≤ Q := by
    dsimp [Q]
    nlinarith [hW, hSc]
  have hfactor : 2 * W * (1 + Sc) ≤ Q := by
    dsimp [Q]
    nlinarith [hW, hSc]
  have hsmall' : ε * Q ^ m ≤ 1 := by simpa [Q, Sc] using hsmall
  have hstep : ∀ (r : ℕ) (i : Fin m), m - r ≤ i.val → j ≤ i →
      ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤ ε * Q ^ (m - i.val) := by
    intro r
    induction r with
    | zero =>
        intro i hi hji
        omega
    | succ r ih =>
        intro i hi hji
        by_cases htail : m - r ≤ i.val
        · exact ih i htail hji
        · have hnew : i.val = m - (r + 1) := by omega
          by_cases hfree : i ∈ Set.range F.freeNode
          · let t := Classical.choose hfree
            have ht : F.freeNode t = i := Classical.choose_spec hfree
            rw [additive_flagScaleVector_free (F := F) B' X' hfree,
              additive_flagScaleVector_free (F := F) B X hfree]
            have hjt : j ≤ F.freeNode t := by simpa [ht] using hji
            have hXt := hX t hjt
            have hq : 1 ≤ Q ^ (m - i.val) := one_le_pow₀ hQ
            calc
              ‖X' t - X t‖ ≤ ε := hXt
              _ ≤ ε * Q ^ (m - i.val) := by nlinarith [hε, hq]
          · let Z' : Fin m → ℂ := flagScaleVector F B' X'
            let Z : Fin m → ℂ := flagScaleVector F B X
            let d : ℕ := m - (i.val + 1)
            have hd : d + 1 = m - i.val := by
              dsimp [d]
              omega
            have hrec : ∀ q : Fin m, i < q →
                ‖Z' q - Z q‖ ≤ ε * Q ^ (m - q.val) := by
              intro q hiq
              have htailq : m - r ≤ q.val := by
                have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
                omega
              exact ih q htailq (le_trans hji (le_of_lt hiq))
            have hdep' := additive_flagScaleVector_dependent (F := F) B' X' hfree
            have hdep := additive_flagScaleVector_dependent (F := F) B X hfree
            let U' : ℂ := ∑ q, (F.coefficient i q : ℂ) * Z' q + B' i
            let U : ℂ := ∑ q, (F.coefficient i q : ℂ) * Z q + B i
            let Δ : ℂ := U' - U
            have hU' : Z' i = Complex.exp U' := by simpa [Z', U'] using hdep'
            have hU : Z i = Complex.exp U := by simpa [Z, U] using hdep
            have hΔeq : Δ =
                (∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)) + (B' i - B i) := by
              dsimp [Δ, U', U]
              have hsplit :
                  (∑ q, (F.coefficient i q : ℂ) * Z' q) + B' i -
                    ((∑ q, (F.coefficient i q : ℂ) * Z q) + B i) =
                    ((∑ q, (F.coefficient i q : ℂ) * Z' q) -
                      (∑ q, (F.coefficient i q : ℂ) * Z q)) + (B' i - B i) := by abel
              rw [hsplit, ← Finset.sum_sub_distrib]
              congr 1
              apply Finset.sum_congr rfl
              intro q _
              ring
            have hrowSum : ∑ q, |F.coefficient i q| ≤ Sc := by
              dsimp [Sc]
              exact Finset.single_le_sum
                (f := fun a : Fin m => ∑ q, |F.coefficient a q|)
                (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (Finset.mem_univ i)
            have hDeltaSum :
                ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ ≤
                  Sc * (ε * Q ^ d) := by
              calc
                ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ ≤
                    ∑ q, ‖(F.coefficient i q : ℂ) * (Z' q - Z q)‖ := norm_sum_le _ _
                _ ≤ ∑ q, |F.coefficient i q| * (ε * Q ^ d) := by
                    apply Finset.sum_le_sum
                    intro q _
                    by_cases hiq : i < q
                    · have hpow : m - q.val ≤ d := by
                        dsimp [d]
                        have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
                        omega
                      have hbound := hrec q hiq
                      calc
                        ‖(F.coefficient i q : ℂ) * (Z' q - Z q)‖ =
                            |F.coefficient i q| * ‖Z' q - Z q‖ := by
                              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                        _ ≤ |F.coefficient i q| * (ε * Q ^ (m - q.val)) :=
                              mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
                        _ ≤ |F.coefficient i q| * (ε * Q ^ d) := by gcongr
                    · have hqi : q ≤ i := le_of_not_gt hiq
                      have hzero := F.triangular i q hqi
                      simp [hzero]
                _ = (∑ q, |F.coefficient i q|) * (ε * Q ^ d) := by
                    rw [← Finset.sum_mul]
                _ ≤ Sc * (ε * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hrowSum (by positivity)
            have hQpow : 1 ≤ Q ^ d := one_le_pow₀ hQ
            have hDeltabound : ‖Δ‖ ≤ (1 + Sc) * (ε * Q ^ d) := by
              rw [hΔeq]
              calc
                ‖(∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)) + (B' i - B i)‖ ≤
                    ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ + ‖B' i - B i‖ := norm_add_le _ _
                _ ≤ Sc * (ε * Q ^ d) + ε := add_le_add hDeltaSum (hB i)
                _ ≤ (1 + Sc) * (ε * Q ^ d) := by nlinarith [hε, hSc, hQpow]
            have hdle : d + 1 ≤ m := by dsimp [d]; omega
            have hDeltaLeOne : ‖Δ‖ ≤ 1 := by
              calc
                ‖Δ‖ ≤ (1 + Sc) * (ε * Q ^ d) := hDeltabound
                _ ≤ Q * (ε * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hQSc (by positivity)
                _ = ε * Q ^ (d + 1) := by rw [pow_succ]; ring
                _ ≤ ε * Q ^ m :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hdle) hε
                _ ≤ 1 := hsmall'
            have hdiff : Z' i - Z i = Z i * (Complex.exp Δ - 1) := by
              rw [hU', hU]
              have hUadd : U' = U + Δ := by dsimp [Δ]; ring
              rw [hUadd, Complex.exp_add]
              ring
            have hnormExp := Complex.norm_exp_sub_one_le hDeltaLeOne
            have hZi : ‖Z i‖ ≤ W := by simpa [Z] using hZ i hji
            calc
              ‖Z' i - Z i‖ = ‖Z i‖ * ‖Complex.exp Δ - 1‖ := by rw [hdiff, norm_mul]
              _ ≤ W * (2 * ‖Δ‖) :=
                mul_le_mul hZi hnormExp (norm_nonneg _) (by positivity)
              _ ≤ W * (2 * ((1 + Sc) * (ε * Q ^ d))) := by gcongr
              _ = (2 * W * (1 + Sc)) * (ε * Q ^ d) := by ring
              _ ≤ Q * (ε * Q ^ d) := mul_le_mul_of_nonneg_right hfactor (by positivity)
              _ = ε * Q ^ (d + 1) := by rw [pow_succ]; ring
              _ = ε * Q ^ (m - i.val) := by rw [hd]
  intro i hji
  have h := hstep m i (by omega) hji
  have hpow : m - i.val ≤ m := by omega
  calc
    ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤ ε * Q ^ (m - i.val) := h
    _ ≤ ε * Q ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hpow) hε

private theorem analytic_lipschitz_on_two_balls
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c : ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ) {f : ComplexSpace n → E}
    (hf : AnalyticOnNhd ℂ f (Metric.ball c (4 * ρ))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.ball c (2 * ρ), ∀ y ∈ Metric.ball c (2 * ρ),
      ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  let K₃ := Metric.closedBall c (3 * ρ)
  have hK₃ : IsCompact K₃ := isCompact_closedBall c (3 * ρ)
  have hK₃sub : K₃ ⊆ Metric.ball c (4 * ρ) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    calc
      dist z c ≤ 3 * ρ := hz
      _ < 4 * ρ := by nlinarith
  have hderiv : AnalyticOnNhd ℂ (fderiv ℂ f) (Metric.ball c (4 * ρ)) := hf.fderiv
  have hderivCont : ContinuousOn (fderiv ℂ f) K₃ :=
    hderiv.continuousOn.mono hK₃sub
  obtain ⟨M, hM⟩ := hK₃.exists_bound_of_continuousOn hderivCont
  let L := max M 0
  have hL : 0 ≤ L := le_max_right _ _
  have hderivBound : ∀ z ∈ K₃, ‖fderiv ℂ f z‖ ≤ L := by
    intro z hz
    exact (hM z hz).trans (le_max_left _ _)
  have hballConvex : Convex ℝ (Metric.ball c (2 * ρ)) := convex_ball c (2 * ρ)
  refine ⟨L, hL, ?_⟩
  intro x hx y hy
  calc
    ‖f y - f x‖ = ‖f x - f y‖ := norm_sub_rev _ _
    _ ≤ L * ‖x - y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := f) (s := Metric.ball c (2 * ρ))
        (fun z hz => by
          have hz4 : z ∈ Metric.ball c (4 * ρ) := by
            rw [Metric.mem_ball] at hz ⊢
            linarith
          exact ((hf z hz4).differentiableAt).restrictScalars ℝ)
        (fun z hz => by
          have hz3 : z ∈ K₃ := by
            rw [Metric.mem_ball] at hz
            rw [Metric.mem_closedBall]
            linarith
          have hz4 : z ∈ Metric.ball c (4 * ρ) := hK₃sub hz3
          have hd : DifferentiableAt ℂ f z := (hf z hz4).differentiableAt
          rw [hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.norm_restrictScalars]
          exact hderivBound z hz3)
        hballConvex hy hx
    _ = L * ‖y - x‖ := by rw [norm_sub_rev y x]

private theorem analytic_bound_on_closed_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c : ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ) {f : ComplexSpace n → E}
    (hf : AnalyticOnNhd ℂ f (Metric.ball c (4 * ρ))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Metric.closedBall c ρ, ‖f x‖ ≤ M := by
  let Kρ := Metric.closedBall c ρ
  have hKρ : IsCompact Kρ := isCompact_closedBall c ρ
  have hKρsub : Kρ ⊆ Metric.ball c (4 * ρ) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    calc
      dist z c ≤ ρ := hz
      _ < 4 * ρ := by nlinarith
  obtain ⟨M, hM⟩ := hKρ.exists_bound_of_continuousOn (hf.continuousOn.mono hKρsub)
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hM x hx).trans (le_max_left _ _)

private theorem flag_complex_clock_motion
    {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (E : FlagChartExtension D) (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart_local c))
    (x x₀ : ComplexSpace (n + k)) {S L : ℝ}
    (hS : ∀ l, ‖flagScales E x l - flagScales E x₀ l‖ ≤ S)
    (hO : ‖o.value (complexOrdinaryPart x) - o.value (complexOrdinaryPart x₀)‖ ≤ L) :
    ‖flagComplexClock_local E c o x - flagComplexClock_local E c o x₀‖ ≤
      (∑ l, |clockCoefficients_local c l|) * S + L := by
  let coeff := clockCoefficients_local c
  have hsum : (∑ l, (coeff l : ℂ) * flagScales E x l) -
      (∑ l, (coeff l : ℂ) * flagScales E x₀ l) =
      ∑ l, (coeff l : ℂ) * (flagScales E x l - flagScales E x₀ l) := by
    calc
      _ = ∑ l, ((coeff l : ℂ) * flagScales E x l -
          (coeff l : ℂ) * flagScales E x₀ l) := (Finset.sum_sub_distrib _ _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l hl
        ring
  have hdecomp : flagComplexClock_local E c o x - flagComplexClock_local E c o x₀ =
      (∑ l, (coeff l : ℂ) * (flagScales E x l - flagScales E x₀ l)) +
        (o.value (complexOrdinaryPart x) - o.value (complexOrdinaryPart x₀)) := by
    unfold flagComplexClock_local
    calc
      _ = ((∑ l, (coeff l : ℂ) * flagScales E x l) -
          (∑ l, (coeff l : ℂ) * flagScales E x₀ l)) +
          (o.value (complexOrdinaryPart x) - o.value (complexOrdinaryPart x₀)) := by abel
      _ = _ := by rw [hsum]
  rw [hdecomp]
  calc
    _ ≤ ‖∑ l, (coeff l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ +
        ‖o.value (complexOrdinaryPart x) - o.value (complexOrdinaryPart x₀)‖ := norm_add_le _ _
    _ ≤ ∑ l, ‖(coeff l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ + L := by
      have hnormsum :
          ‖∑ l, (coeff l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ ≤
            ∑ l, ‖(coeff l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ := norm_sum_le _ _
      exact add_le_add hnormsum hO
    _ ≤ ∑ l, |coeff l| * S + L := by
      gcongr with l
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hS l) (abs_nonneg _)
    _ = (∑ l, |coeff l|) * S + L := by rw [Finset.sum_mul]

/- Proof sketch (at the initial band, for both clocks). Let
`ρ := additiveChartRadius G`, `E₀ := additiveBaseExtension D`, `Y₀ := additiveBaseChartData G`;
`ball (complexify b) (4ρ) ⊆ Y₀.ordinaryDomain` (`ball_additiveChartRadius`). A holomorphic function on
the open `ball (complexify b) (4ρ)` has bounded derivative on the compact `closedBall
(complexify b) (3ρ)`, hence is Lipschitz on `ball (complexify b) (2ρ)` by the mean value inequality.
Use `Lb` for the background vector, `Lc` for the two clock remainders, and `Ld` for `Y₀.boundedOrd`;
`Mc` bounds the outer clock remainder on `closedBall (complexify b) ρ`. Set `A := 1 + Lb`,
`Sc := ∑ i, ∑ l, |F.coefficient i l|`, and
`Sk := ∑ l, (|clockCoefficients_local (G.clockExpression 0) l| +
|clockCoefficients_local (G.clockExpression 1) l|)`. Choose `C₀ ≥ 1` with `C₀ ≥ 1/ρ`,
`C₀ ≥ 16 (1 + Sc) A`, `C₀ ≥ 4 (Sk A + Lc + Ld + 1) / δ`, and `C₀ ≥ Sk + Mc`. For
`r := 1 / (C₀ W)^(m+1) ≤ 1/C₀ ≤ ρ`, the ordinary part moves by less than `r` and remains in
`ball (complexify b) (2ρ) ⊆ Y₀.ordinaryDomain`. Backgrounds move by `≤ Lb r`, free coordinates by
`≤ r`; the triangular scale perturbation estimate with `δ' := A r` gives scale changes at most
`A / (C₀ W) ≤ 1`. Each clock is `∑ l, c l * flagScales E₀ x l + Y₀.clockᵢ.value (ord x)`; its motion is
at most `Sk A / C₀ + Lc / C₀ < δ`. The bounded point moves by at most `Ld r < δ`. At `x₀`,
`‖Q₀‖ ≤ Sk W + Mc ≤ C₀ W`. -/
set_option maxHeartbeats 1000000
/-- On complex balls of radius `(C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the
restricted ball and whose scales are all bounded by `W`, the ordinary part stays in the
unrestricted chart data, both clocks and the bounded arguments move by less than `δ`, and the
outer clock at the centre is at most `C₀ W`.
Source: `07-regular.tex:528–557`; `06-additive.tex:1209–1230`. -/
theorem additivePoint_motion (G : PrimitiveFlagMap model D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ W : ℝ, 1 ≤ W →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveChartRadius G) →
        (∀ l, ‖flagScales (additiveBaseExtension D) x₀ l‖ ≤ W) →
        ‖x - x₀‖ < 1 / (C₀ * W) ^ (m + 1) →
        complexOrdinaryPart x ∈ (additiveBaseChartData G).ordinaryDomain ∧
        ‖((additiveBaseChartData G).point x).1 - ((additiveBaseChartData G).point x₀).1‖ < δ ∧
        ‖((additiveBaseChartData G).point x).2.1 - ((additiveBaseChartData G).point x₀).2.1‖ < δ ∧
        ‖((additiveBaseChartData G).point x).2.2 - ((additiveBaseChartData G).point x₀).2.2‖ < δ ∧
        ‖((additiveBaseChartData G).point x₀).2.1‖ ≤ C₀ * W := by
  classical
  have hm : 0 < m := by
    cases model with
    | additiveA _ _ =>
        have hp : (G.clockExpression 1).IsPrimary := G.large_clock_regime.1
        cases hclock : G.clockExpression 1 with
        | primary i =>
            rcases (G.primary i).positive_leading with ⟨j, hj, _⟩
            exact Nat.zero_lt_of_lt j.isLt
        | ordinary v => simp [ClockExpression.IsPrimary, hclock] at hp
    | additiveB _ _ =>
        have hp : (G.clockExpression 1).IsPrimary := G.large_clock_regime.1
        cases hclock : G.clockExpression 1 with
        | primary i =>
            rcases (G.primary i).positive_leading with ⟨j, hj, _⟩
            exact Nat.zero_lt_of_lt j.isLt
        | ordinary v => simp [ClockExpression.IsPrimary, hclock] at hp
    | layer _ _ =>
        have hp : (G.clockExpression 0).IsPrimary := G.large_clock_regime.1
        cases hclock : G.clockExpression 0 with
        | primary i =>
            rcases (G.primary i).positive_leading with ⟨j, hj, _⟩
            exact Nat.zero_lt_of_lt j.isLt
        | ordinary v => simp [ClockExpression.IsPrimary, hclock] at hp
    | stable _ _ =>
        have hp : (G.clockExpression 0).IsPrimary := G.large_clock_regime.1
        cases hclock : G.clockExpression 0 with
        | primary i =>
            rcases (G.primary i).positive_leading with ⟨j, hj, _⟩
            exact Nat.zero_lt_of_lt j.isLt
        | ordinary v => simp [ClockExpression.IsPrimary, hclock] at hp
    | mixed _ _ =>
        have hp : (G.clockExpression 0).IsPrimary := G.large_clock_regime.1
        cases hclock : G.clockExpression 0 with
        | primary i =>
            rcases (G.primary i).positive_leading with ⟨j, hj, _⟩
            exact Nat.zero_lt_of_lt j.isLt
        | ordinary v => simp [ClockExpression.IsPrimary, hclock] at hp
  let ρ := additiveChartRadius G
  let E₀ := additiveBaseExtension D
  let Y₀ := additiveBaseChartData G
  have hρ : 0 < ρ := by dsimp [ρ]; exact additiveChartRadius_pos G
  have hroom4 : Metric.ball (complexify b) (4 * ρ) ⊆ Y₀.ordinaryDomain := by
    dsimp [ρ, Y₀]
    exact ball_additiveChartRadius G
  have hbackgroundAna : AnalyticOnNhd ℂ (fun w : ComplexSpace n => E₀.background w)
      (Metric.ball (complexify b) (4 * ρ)) := by
    rw [analyticOnNhd_pi_iff]
    intro l
    apply (E₀.background_analytic l).mono
    intro w hw
    exact (hroom4 hw).1.1.1
  have hclock0Ana : AnalyticOnNhd ℂ Y₀.clock0.value
      (Metric.ball (complexify b) (4 * ρ)) := by
    apply Y₀.clock0.analytic.mono
    intro w hw
    rcases hroom4 hw with ⟨⟨⟨_, h⟩, _⟩, _⟩
    exact h
  have hclock1Ana : AnalyticOnNhd ℂ Y₀.clock1.value
      (Metric.ball (complexify b) (4 * ρ)) := by
    apply Y₀.clock1.analytic.mono
    intro w hw
    rcases hroom4 hw with ⟨⟨⟨_, _⟩, h⟩, _⟩
    exact h
  have hboundedAna : AnalyticOnNhd ℂ Y₀.boundedOrd
      (Metric.ball (complexify b) (4 * ρ)) := by
    change AnalyticOnNhd ℂ (fun w : ComplexSpace n => fun j => (Y₀.bounded j).value w)
      (Metric.ball (complexify b) (4 * ρ))
    rw [analyticOnNhd_pi_iff]
    intro j
    apply (Y₀.bounded j).analytic.mono
    intro w hw
    rcases hroom4 hw with ⟨⟨⟨_, _⟩, _⟩, hb⟩
    exact Set.mem_iInter.mp hb j
  obtain ⟨Lb, hLb, hbackgroundLip⟩ :=
    analytic_lipschitz_on_two_balls hρ hbackgroundAna
  obtain ⟨Lc₀, hLc₀, hclock0Lip⟩ := analytic_lipschitz_on_two_balls hρ hclock0Ana
  obtain ⟨Lc₁, hLc₁, hclock1Lip⟩ := analytic_lipschitz_on_two_balls hρ hclock1Ana
  obtain ⟨Ld, hLd, hboundedLip⟩ := analytic_lipschitz_on_two_balls hρ hboundedAna
  obtain ⟨Mc, hMc, hclock1Bound⟩ := analytic_bound_on_closed_ball hρ hclock1Ana
  let Lc := max Lc₀ Lc₁
  have hLc : 0 ≤ Lc := le_trans hLc₀ (le_max_left _ _)
  let A := 1 + Lb
  have hA : 1 ≤ A := by dsimp [A]; linarith [hLb]
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  let Sc := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  have hSc : 0 ≤ Sc := by
    dsimp [Sc]
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro l hl
    exact abs_nonneg _
  let Sk := ∑ l : Fin m,
    (|clockCoefficients_local (G.clockExpression 0) l| +
      |clockCoefficients_local (G.clockExpression 1) l|)
  have hSk : 0 ≤ Sk := by
    dsimp [Sk]
    apply Finset.sum_nonneg
    intro l hl
    positivity
  let C₀ := max 1 (max (1 / ρ)
    (max (16 * (1 + Sc) * A)
      (max (4 * (Sk * A + Lc + Ld + 1) / δ) (Sk + Mc))))
  have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; exact le_max_left _ _
  have hCρ : 1 / ρ ≤ C₀ := by
    change 1 / ρ ≤ max 1 (max (1 / ρ)
      (max (16 * (1 + Sc) * A)
        (max (4 * (Sk * A + Lc + Ld + 1) / δ) (Sk + Mc))))
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hCscale : 16 * (1 + Sc) * A ≤ C₀ := by
    change 16 * (1 + Sc) * A ≤ max 1 (max (1 / ρ)
      (max (16 * (1 + Sc) * A)
        (max (4 * (Sk * A + Lc + Ld + 1) / δ) (Sk + Mc))))
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCdelta : 4 * (Sk * A + Lc + Ld + 1) / δ ≤ C₀ := by
    change 4 * (Sk * A + Lc + Ld + 1) / δ ≤ max 1 (max (1 / ρ)
      (max (16 * (1 + Sc) * A)
        (max (4 * (Sk * A + Lc + Ld + 1) / δ) (Sk + Mc))))
    exact (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hCclock : Sk + Mc ≤ C₀ := by
    change Sk + Mc ≤ max 1 (max (1 / ρ)
      (max (16 * (1 + Sc) * A)
        (max (4 * (Sk * A + Lc + Ld + 1) / δ) (Sk + Mc))))
    exact (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  refine ⟨C₀, hC₀, ?_⟩
  intro W hW x₀ x hx₀ hscale₀ hdist
  let r := 1 / (C₀ * W) ^ (m + 1)
  let j0 : Fin m := ⟨0, hm⟩
  let w₀ := complexOrdinaryPart x₀
  let w := complexOrdinaryPart x
  let B₀ := E₀.background w₀
  let B := E₀.background w
  let X₀ := complexFreePart x₀
  let X := complexFreePart x
  have hWpos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hbase : 1 ≤ C₀ * W := by nlinarith [hC₀, hW]
  have hden : 0 < C₀ * W := mul_pos hC₀pos hWpos
  have hpowbase : 1 ≤ (C₀ * W) ^ m := one_le_pow₀ hbase
  have hpowden : C₀ ≤ (C₀ * W) ^ (m + 1) := by
    calc
      C₀ ≤ C₀ * W := by nlinarith [hC₀, hW]
      _ = 1 * (C₀ * W) := by ring
      _ ≤ (C₀ * W) ^ m * (C₀ * W) :=
        mul_le_mul_of_nonneg_right hpowbase hden.le
      _ = (C₀ * W) ^ (m + 1) := by rw [pow_succ]
  have hrC : r ≤ 1 / C₀ := by
    dsimp [r]
    exact one_div_le_one_div_of_le hC₀pos hpowden
  have hrρ : r ≤ ρ := by
    have hInv : 1 / C₀ ≤ ρ := by
      apply (div_le_iff₀ hC₀pos).2
      have hmul := (div_le_iff₀ hρ).1 hCρ
      nlinarith [hmul]
    exact hrC.trans hInv
  have hordDiff : ‖w - w₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - x₀))).2
    intro j
    simpa [w, w₀, complexOrdinaryPart] using
      (norm_le_pi_norm (x - x₀) (Fin.castAdd k j))
  have hfreeDiff : ‖X - X₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - x₀))).2
    intro j
    simpa [X, X₀, complexFreePart] using
      (norm_le_pi_norm (x - x₀) (Fin.natAdd n j))
  have hOrdDiffLt : ‖w - w₀‖ < r := lt_of_le_of_lt hordDiff hdist
  have hw₀ρ : dist w₀ (complexify b) < ρ := by
    simpa [w₀, ρ] using hx₀
  have hw₀2 : w₀ ∈ Metric.ball (complexify b) (2 * ρ) := by
    rw [Metric.mem_ball]
    linarith
  have hw2 : w ∈ Metric.ball (complexify b) (2 * ρ) := by
    rw [Metric.mem_ball]
    calc
      dist w (complexify b) ≤ dist w w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
      _ = ‖w - w₀‖ + dist w₀ (complexify b) := by rw [dist_eq_norm]
      _ < r + ρ := add_lt_add_of_lt_of_le hOrdDiffLt (le_of_lt hw₀ρ)
      _ ≤ 2 * ρ := by nlinarith [hrρ]
  have hw4 : w ∈ Metric.ball (complexify b) (4 * ρ) :=
    Metric.ball_subset_ball (by nlinarith [hρ]) hw2
  have hordinary : w ∈ Y₀.ordinaryDomain := hroom4 hw4
  have hbackgroundMove : ‖B - B₀‖ ≤ Lb * ‖w - w₀‖ := hbackgroundLip w₀ hw₀2 w hw2
  have hbackgroundCoords : ∀ l, ‖B l - B₀ l‖ ≤ (1 + Lb) * r := by
    intro l
    have hcoord : ‖B l - B₀ l‖ ≤ ‖B - B₀‖ := norm_le_pi_norm (B - B₀) l
    calc
      ‖B l - B₀ l‖ ≤ Lb * ‖w - w₀‖ := hcoord.trans hbackgroundMove
      _ ≤ Lb * r := mul_le_mul_of_nonneg_left (le_of_lt hOrdDiffLt) hLb
      _ ≤ (1 + Lb) * r := by nlinarith [hLb, (show 0 ≤ r by positivity)]
  let δ' := (1 + Lb) * r
  let Q := 4 * (1 + Sc) * W
  have hScFactor : 4 * (1 + Sc) ≤ C₀ := by
    have hfour : 0 ≤ 4 * (1 + Sc) := by positivity
    have hAprod : 0 ≤ (1 + Sc) * A := mul_nonneg (by linarith [hSc]) (by linarith [hLb])
    have hstep : 4 * (1 + Sc) ≤ 16 * (1 + Sc) * A := by
      calc
        4 * (1 + Sc) ≤ 4 * (1 + Sc) * A := by
          simpa using mul_le_mul_of_nonneg_left hA hfour
        _ ≤ 16 * (1 + Sc) * A := by nlinarith [hAprod]
    exact hstep.trans hCscale
  have hQle : Q ≤ C₀ * W := by
    dsimp [Q]
    exact mul_le_mul_of_nonneg_right hScFactor (le_trans zero_le_one hW)
  have hQpow : Q ^ m ≤ (C₀ * W) ^ m :=
    pow_le_pow_left₀ (by positivity) hQle m
  have hQpow' : (4 * (1 + Sc) * W) ^ m ≤ (C₀ * W) ^ m := by
    simpa [Q] using hQpow
  have hcancel : (1 / (C₀ * W) ^ (m + 1)) * (C₀ * W) ^ m = 1 / (C₀ * W) := by
    rw [pow_succ]
    field_simp [ne_of_gt hden]
  have hScaleBound : δ' * Q ^ m ≤ A / (C₀ * W) := by
    dsimp [δ', r, Q]
    calc
      (1 + Lb) * (1 / (C₀ * W) ^ (m + 1)) *
          (4 * (1 + Sc) * W) ^ m ≤
        (1 + Lb) * (1 / (C₀ * W) ^ (m + 1)) * (C₀ * W) ^ m := by
          have hinner :
              (1 / (C₀ * W) ^ (m + 1)) * (4 * (1 + Sc) * W) ^ m ≤
                (1 / (C₀ * W) ^ (m + 1)) * (C₀ * W) ^ m :=
            mul_le_mul_of_nonneg_left hQpow' (by positivity)
          calc
            _ = (1 + Lb) *
                ((1 / (C₀ * W) ^ (m + 1)) * (4 * (1 + Sc) * W) ^ m) := by ring
            _ ≤ (1 + Lb) *
                ((1 / (C₀ * W) ^ (m + 1)) * (C₀ * W) ^ m) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = _ := by ring
      _ = (1 + Lb) * ((1 / (C₀ * W) ^ (m + 1)) * (C₀ * W) ^ m) := by ring
      _ = A / (C₀ * W) := by rw [hcancel]; simp [A, div_eq_mul_inv]
  have hA_C₀ : A ≤ C₀ := by
    have hcoef : 1 ≤ 16 * (1 + Sc) := by linarith [hSc]
    calc
      A = 1 * A := by ring
      _ ≤ (16 * (1 + Sc)) * A := mul_le_mul_of_nonneg_right hcoef (le_trans zero_le_one hA)
      _ = 16 * (1 + Sc) * A := by ring
      _ ≤ C₀ := hCscale
  have hScaleBoundOne : A / (C₀ * W) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    have hle : A ≤ C₀ * W := by nlinarith [hA_C₀, hW, hC₀pos]
    simpa using hle
  have hScalesSmall : δ' * Q ^ m ≤ 1 := hScaleBound.trans hScaleBoundOne
  have hscales : ∀ l, j0 ≤ l →
      ‖flagScales E₀ x l - flagScales E₀ x₀ l‖ ≤ A / (C₀ * W) := by
    intro l hl
    have hsmall : δ' * (4 * (1 + ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * W) ^ m ≤ 1 := by
      simpa [Sc, Q] using hScalesSmall
    have hpert := additive_flagScaleVector_perturb (F := F) j0
      (B := B₀) (B' := B) (X := X₀) (X' := X) (ε := δ') hW (by positivity)
      (by
        intro i hi
        simpa [flagScales, E₀, B₀, X₀] using hscale₀ i)
      (by
        intro i
        have hi : ‖B i - B₀ i‖ ≤ δ' := by simpa [δ'] using hbackgroundCoords i
        simpa [flagScales, E₀, B, B₀, X, X₀] using hi)
      (by
        intro i hi
        have hi' : ‖X i - X₀ i‖ ≤ ‖x - x₀‖ := by
          exact (norm_le_pi_norm (X - X₀) i).trans hfreeDiff
        have hi'' : ‖X i - X₀ i‖ ≤ r := hi'.trans (le_of_lt hdist)
        have hδr : r ≤ δ' := by
          change r ≤ (1 + Lb) * r
          calc
            r = 1 * r := by ring
            _ ≤ (1 + Lb) * r :=
              mul_le_mul_of_nonneg_right (by linarith [hLb]) (by positivity)
        simpa [flagScales, E₀, B, B₀, X, X₀] using hi''.trans hδr)
      hsmall
    have hpert' := hpert l hl
    simpa [flagScales, E₀, B, B₀, X, X₀, Q, Sc] using hpert'.trans hScaleBound
  have hboundMove : ‖Y₀.boundedOrd w - Y₀.boundedOrd w₀‖ ≤ Ld * ‖w - w₀‖ :=
    hboundedLip w₀ hw₀2 w hw2
  have hboundMoveLt : ‖Y₀.boundedOrd w - Y₀.boundedOrd w₀‖ < δ := by
    have hnum : Ld ≤ Sk * A + Lc + Ld + 1 := by nlinarith [hSk, hLc, hA]
    have hfraction : Ld / C₀ ≤ δ / 4 := by
      apply (div_le_iff₀ hC₀pos).2
      have hprod : 4 * (Sk * A + Lc + Ld + 1) ≤ C₀ * δ :=
        (div_le_iff₀ hδ).1 hCdelta
      nlinarith [hnum, hLd]
    calc
      ‖Y₀.boundedOrd w - Y₀.boundedOrd w₀‖ ≤ Ld * r := by
        exact hboundMove.trans (mul_le_mul_of_nonneg_left (le_of_lt hOrdDiffLt) hLd)
      _ ≤ Ld / C₀ := by
        rw [div_eq_mul_inv]
        have hrC' : r ≤ C₀⁻¹ := by simpa [one_div] using hrC
        exact mul_le_mul_of_nonneg_left hrC' hLd
      _ ≤ δ / 4 := hfraction
      _ < δ := by linarith [hδ]
  have hclock0Move : ‖Y₀.clock0Val x - Y₀.clock0Val x₀‖ < δ := by
    have hrem : ‖Y₀.clock0.value w - Y₀.clock0.value w₀‖ ≤ Lc * ‖w - w₀‖ := by
      exact (hclock0Lip w₀ hw₀2 w hw2).trans
        (mul_le_mul_of_nonneg_right (le_max_left Lc₀ Lc₁) (norm_nonneg _))
    have hcoeff : ∑ l : Fin m, |clockCoefficients_local (G.clockExpression 0) l| ≤ Sk := by
      dsimp [Sk]
      calc
        _ ≤ ∑ l : Fin m,
            (|clockCoefficients_local (G.clockExpression 0) l| +
              |clockCoefficients_local (G.clockExpression 1) l|) := by
            apply Finset.sum_le_sum
            intro l hl
            linarith [abs_nonneg (clockCoefficients_local (G.clockExpression 1) l)]
        _ = _ := rfl
    have hsum := flag_complex_clock_motion E₀ (G.clockExpression 0) Y₀.clock0 x x₀
      (S := A / (C₀ * W))
      (fun l => by
        have hl : j0 ≤ l := Fin.le_iff_val_le_val.mpr (by simp [j0])
        exact hscales l hl)
      hrem
    have hnum : Sk * A + Lc ≤ Sk * A + Lc + Ld + 1 := by linarith [hLd]
    have hfraction : (Sk * A + Lc) / C₀ ≤ δ / 4 := by
      apply (div_le_iff₀ hC₀pos).2
      have hprod : 4 * (Sk * A + Lc + Ld + 1) ≤ C₀ * δ :=
        (div_le_iff₀ hδ).1 hCdelta
      nlinarith [hnum]
    have hSnonneg : 0 ≤ A / (C₀ * W) := by positivity
    have hbaseW : C₀ ≤ C₀ * W := by
      calc
        C₀ = C₀ * 1 := by ring
        _ ≤ C₀ * W := mul_le_mul_of_nonneg_left hW hC₀pos.le
    have hcoeffScaled :
        (∑ l : Fin m, |clockCoefficients_local (G.clockExpression 0) l|) *
            (A / (C₀ * W)) ≤ (Sk * A) / C₀ := by
      calc
        _ ≤ Sk * (A / (C₀ * W)) := mul_le_mul_of_nonneg_right hcoeff hSnonneg
        _ = (Sk * A) / (C₀ * W) := by rw [mul_div_assoc]
        _ ≤ (Sk * A) / C₀ := by
          exact div_le_div_of_nonneg_left
            (mul_nonneg hSk (le_trans zero_le_one hA)) hC₀pos hbaseW
    have hle : ‖Y₀.clock0Val x - Y₀.clock0Val x₀‖ ≤ (Sk * A + Lc) / C₀ := by
      calc
        _ ≤ (∑ l : Fin m, |clockCoefficients_local (G.clockExpression 0) l|) *
              (A / (C₀ * W)) + Lc * ‖w - w₀‖ := hsum
        _ ≤ (Sk * A) / C₀ + Lc / C₀ := by
              apply add_le_add
              · exact hcoeffScaled
              · calc
                  Lc * ‖w - w₀‖ ≤ Lc * r :=
                    mul_le_mul_of_nonneg_left (le_of_lt hOrdDiffLt) hLc
                  _ ≤ Lc * (1 / C₀) := mul_le_mul_of_nonneg_left hrC hLc
                  _ = Lc / C₀ := by simp [div_eq_mul_inv]
        _ = (Sk * A + Lc) / C₀ := by rw [add_div]
    exact lt_of_le_of_lt hle (lt_of_le_of_lt hfraction (by linarith [hδ]))
  have hclock1Move : ‖Y₀.clock1Val x - Y₀.clock1Val x₀‖ < δ := by
    have hrem : ‖Y₀.clock1.value w - Y₀.clock1.value w₀‖ ≤ Lc * ‖w - w₀‖ := by
      exact (hclock1Lip w₀ hw₀2 w hw2).trans
        (mul_le_mul_of_nonneg_right (le_max_right Lc₀ Lc₁) (norm_nonneg _))
    have hcoeff : ∑ l : Fin m, |clockCoefficients_local (G.clockExpression 1) l| ≤ Sk := by
      dsimp [Sk]
      calc
        _ ≤ ∑ l : Fin m,
            (|clockCoefficients_local (G.clockExpression 0) l| +
              |clockCoefficients_local (G.clockExpression 1) l|) := by
            apply Finset.sum_le_sum
            intro l hl
            linarith [abs_nonneg (clockCoefficients_local (G.clockExpression 0) l)]
        _ = _ := rfl
    have hsum := flag_complex_clock_motion E₀ (G.clockExpression 1) Y₀.clock1 x x₀
      (S := A / (C₀ * W))
      (fun l => by
        have hl : j0 ≤ l := Fin.le_iff_val_le_val.mpr (by simp [j0])
        exact hscales l hl)
      hrem
    have hnum : Sk * A + Lc ≤ Sk * A + Lc + Ld + 1 := by linarith [hLd]
    have hfraction : (Sk * A + Lc) / C₀ ≤ δ / 4 := by
      apply (div_le_iff₀ hC₀pos).2
      have hprod : 4 * (Sk * A + Lc + Ld + 1) ≤ C₀ * δ :=
        (div_le_iff₀ hδ).1 hCdelta
      nlinarith [hnum]
    have hSnonneg : 0 ≤ A / (C₀ * W) := by positivity
    have hbaseW : C₀ ≤ C₀ * W := by
      calc
        C₀ = C₀ * 1 := by ring
        _ ≤ C₀ * W := mul_le_mul_of_nonneg_left hW hC₀pos.le
    have hcoeffScaled :
        (∑ l : Fin m, |clockCoefficients_local (G.clockExpression 1) l|) *
            (A / (C₀ * W)) ≤ (Sk * A) / C₀ := by
      calc
        _ ≤ Sk * (A / (C₀ * W)) := mul_le_mul_of_nonneg_right hcoeff hSnonneg
        _ = (Sk * A) / (C₀ * W) := by rw [mul_div_assoc]
        _ ≤ (Sk * A) / C₀ := by
          exact div_le_div_of_nonneg_left
            (mul_nonneg hSk (le_trans zero_le_one hA)) hC₀pos hbaseW
    have hle : ‖Y₀.clock1Val x - Y₀.clock1Val x₀‖ ≤ (Sk * A + Lc) / C₀ := by
      calc
        _ ≤ (∑ l : Fin m, |clockCoefficients_local (G.clockExpression 1) l|) *
              (A / (C₀ * W)) + Lc * ‖w - w₀‖ := hsum
        _ ≤ (Sk * A) / C₀ + Lc / C₀ := by
              apply add_le_add
              · exact hcoeffScaled
              · calc
                  Lc * ‖w - w₀‖ ≤ Lc * r :=
                    mul_le_mul_of_nonneg_left (le_of_lt hOrdDiffLt) hLc
                  _ ≤ Lc * (1 / C₀) := mul_le_mul_of_nonneg_left hrC hLc
                  _ = Lc / C₀ := by simp [div_eq_mul_inv]
        _ = (Sk * A + Lc) / C₀ := by rw [add_div]
    exact lt_of_le_of_lt hle (lt_of_le_of_lt hfraction (by linarith [hδ]))
  have hclockBoundCenter : ‖Y₀.clock1Val x₀‖ ≤ Sk * W + Mc := by
    unfold AdditiveChartData.clock1Val flagComplexClock_local
    calc
      ‖∑ l : Fin m, (clockCoefficients_local (G.clockExpression 1) l : ℂ) *
            flagScales E₀ x₀ l + Y₀.clock1.value w₀‖ ≤
          ‖∑ l : Fin m, (clockCoefficients_local (G.clockExpression 1) l : ℂ) *
            flagScales E₀ x₀ l‖ + ‖Y₀.clock1.value w₀‖ := norm_add_le _ _
      _ ≤ (∑ l : Fin m, |clockCoefficients_local (G.clockExpression 1) l|) * W + Mc := by
          apply add_le_add
          · calc
              ‖∑ l : Fin m, (clockCoefficients_local (G.clockExpression 1) l : ℂ) *
                  flagScales E₀ x₀ l‖ ≤
                ∑ l : Fin m, ‖(clockCoefficients_local (G.clockExpression 1) l : ℂ) *
                    flagScales E₀ x₀ l‖ := norm_sum_le _ _
              _ ≤ ∑ l : Fin m, |clockCoefficients_local (G.clockExpression 1) l| * W := by
                  apply Finset.sum_le_sum
                  intro l hl
                  rw [norm_mul, Complex.norm_real]
                  exact mul_le_mul_of_nonneg_left (hscale₀ l) (abs_nonneg _)
              _ = _ := by rw [Finset.sum_mul]
          · exact hclock1Bound w₀ (Metric.mem_closedBall.mpr (le_of_lt hw₀ρ))
      _ ≤ Sk * W + Mc := by
          have hcoeff : ∑ l : Fin m, |clockCoefficients_local (G.clockExpression 1) l| ≤ Sk := by
            dsimp [Sk]
            calc
              _ ≤ ∑ l : Fin m,
                  (|clockCoefficients_local (G.clockExpression 0) l| +
                    |clockCoefficients_local (G.clockExpression 1) l|) := by
                  apply Finset.sum_le_sum
                  intro l hl
                  linarith [abs_nonneg (clockCoefficients_local (G.clockExpression 0) l)]
              _ = _ := rfl
          exact add_le_add
            (mul_le_mul_of_nonneg_right hcoeff (le_trans zero_le_one hW)) le_rfl
  have hcenterBound : ‖Y₀.clock1Val x₀‖ ≤ C₀ * W := by
    calc
      ‖Y₀.clock1Val x₀‖ ≤ Sk * W + Mc := hclockBoundCenter
      _ ≤ (Sk + Mc) * W := by
        calc
          Sk * W + Mc ≤ Sk * W + Mc * W :=
            add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hW hMc)
          _ = (Sk + Mc) * W := by ring
      _ ≤ C₀ * W := mul_le_mul_of_nonneg_right hCclock (le_trans zero_le_one hW)
  refine ⟨?_, ?_, ?_, ?_, hcenterBound⟩
  · exact hordinary
  · simpa [Y₀, AdditiveChartData.point, w, w₀] using hclock0Move
  · simpa [Y₀, AdditiveChartData.point, w, w₀] using hclock1Move
  · simpa [Y₀, AdditiveChartData.point, w, w₀] using hboundMoveLt

end Hilbert16.AdditiveA
