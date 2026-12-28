import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fast_flagScaleStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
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
      change flagScaleStep F B X (T^[r + 1] 0) i =
        flagScaleStep F B X (T^[r] 0) i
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
            have hval : i.val < q.val := by
              simpa only [Fin.lt_def] using hiq
            omega
          rw [ih q hq]

private theorem fast_flagScaleVector_fixed (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  have hstable : ∀ i : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 i = (flagScaleStep F B X)^[m] 0 i := by
    intro i
    exact fast_flagScaleStep_iterate_stable F B X m i (by omega)
  funext i
  simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable i

private theorem fast_flagScaleVector_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ q, (F.coefficient i q : ℂ) * flagScaleVector F B X q + B i) := by
  have h := congrFun (fast_flagScaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem fast_flagScaleVector_free (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∈ Set.range F.freeNode) :
    flagScaleVector F B X i = X (Classical.choose hi) := by
  have h := congrFun (fast_flagScaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem fast_flagScaleVector_perturb (F : FlagSignature m k) (j : Fin m)
    {B B' : ComplexSpace m} {X X' : ComplexSpace k} {W δ : ℝ}
    (hW : 1 ≤ W) (hδ : 0 ≤ δ)
    (hZ : ∀ i, j ≤ i → ‖flagScaleVector F B X i‖ ≤ W)
    (hB : ∀ i, ‖B' i - B i‖ ≤ δ)
    (hX : ∀ t, j ≤ F.freeNode t → ‖X' t - X t‖ ≤ δ)
    (hsmall : δ * (4 * (1 + ∑ i, ∑ q, |F.coefficient i q|) * W) ^ m ≤ 1) :
    ∀ i, j ≤ i →
      ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤
        δ * (4 * (1 + ∑ i, ∑ q, |F.coefficient i q|) * W) ^ m := by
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
  have hsmall' : δ * Q ^ m ≤ 1 := by simpa [Q, Sc] using hsmall
  have hstep : ∀ (r : ℕ) (i : Fin m), m - r ≤ i.val → j ≤ i →
      ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤ δ * Q ^ (m - i.val) := by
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
            rw [fast_flagScaleVector_free F B' X' hfree,
              fast_flagScaleVector_free F B X hfree]
            have hjt : j ≤ F.freeNode t := by simpa [ht] using hji
            have hXt := hX t hjt
            have hq : 1 ≤ Q ^ (m - i.val) := one_le_pow₀ hQ
            calc
              ‖X' t - X t‖ ≤ δ := hXt
              _ ≤ δ * Q ^ (m - i.val) := by nlinarith [hδ, hq]
          · let Z' : Fin m → ℂ := flagScaleVector F B' X'
            let Z : Fin m → ℂ := flagScaleVector F B X
            let d : ℕ := m - (i.val + 1)
            have hd : d + 1 = m - i.val := by
              dsimp [d]
              omega
            have hrec : ∀ q : Fin m, i < q →
                ‖Z' q - Z q‖ ≤ δ * Q ^ (m - q.val) := by
              intro q hiq
              have htailq : m - r ≤ q.val := by
                have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
                omega
              exact ih q htailq (le_trans hji (le_of_lt hiq))
            have hdep' := fast_flagScaleVector_dependent F B' X' hfree
            have hdep := fast_flagScaleVector_dependent F B X hfree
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
                  Sc * (δ * Q ^ d) := by
              calc
                ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ ≤
                    ∑ q, ‖(F.coefficient i q : ℂ) * (Z' q - Z q)‖ := norm_sum_le _ _
                _ ≤ ∑ q, |F.coefficient i q| * (δ * Q ^ d) := by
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
                        _ ≤ |F.coefficient i q| * (δ * Q ^ (m - q.val)) :=
                              mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
                        _ ≤ |F.coefficient i q| * (δ * Q ^ d) := by
                              gcongr
                    · have hqi : q ≤ i := le_of_not_gt hiq
                      have hzero := F.triangular i q hqi
                      simp [hzero]
                _ = (∑ q, |F.coefficient i q|) * (δ * Q ^ d) := by
                    rw [← Finset.sum_mul]
                _ ≤ Sc * (δ * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hrowSum (by positivity)
            have hQpow : 1 ≤ Q ^ d := one_le_pow₀ hQ
            have hDeltabound : ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ d) := by
              rw [hΔeq]
              calc
                ‖(∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)) + (B' i - B i)‖ ≤
                    ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ + ‖B' i - B i‖ := norm_add_le _ _
                _ ≤ Sc * (δ * Q ^ d) + δ := add_le_add hDeltaSum (hB i)
                _ ≤ (1 + Sc) * (δ * Q ^ d) := by nlinarith [hδ, hSc, hQpow]
            have hdle : d + 1 ≤ m := by dsimp [d]; omega
            have hDeltaLeOne : ‖Δ‖ ≤ 1 := by
              calc
                ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ d) := hDeltabound
                _ ≤ Q * (δ * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hQSc (by positivity)
                _ = δ * Q ^ (d + 1) := by rw [pow_succ]; ring
                _ ≤ δ * Q ^ m := by
                    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hdle) hδ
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
              _ ≤ W * (2 * ((1 + Sc) * (δ * Q ^ d))) := by gcongr
              _ = (2 * W * (1 + Sc)) * (δ * Q ^ d) := by ring
              _ ≤ Q * (δ * Q ^ d) :=
                mul_le_mul_of_nonneg_right hfactor (by positivity)
              _ = δ * Q ^ (d + 1) := by rw [pow_succ]; ring
              _ = δ * Q ^ (m - i.val) := by rw [hd]
  intro i hji
  have h := hstep m i (by omega) hji
  have hpow : m - i.val ≤ m := by omega
  calc
    ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤ δ * Q ^ (m - i.val) := h
    _ ≤ δ * Q ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hpow) hδ

private theorem fastCentral_background_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (l : Fin m) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
            L * ‖w - w'‖ := by
  let E := fastExtension D
  let s := Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ E.domain := by
    intro w hw
    have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
    have h := κ.ball_inside hw4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
    exact h.1.1.1
  let f : ComplexSpace n → ℂ := fun w => E.background w l
  have hf : AnalyticOnNhd ℂ f E.domain := E.background_analytic l
  have hderivCont : ContinuousOn (fderiv ℂ f) s := hf.fderiv.continuousOn.mono hsub
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hderivCont
  let L : ℝ := max M 0 + 1
  have hML : M ≤ L := by dsimp [L]; linarith [le_max_left M 0]
  have hLpos : 0 < L := by dsimp [L]; linarith [le_max_right M 0]
  have hderivBound : ∀ w ∈ s, ‖fderiv ℂ f w‖ ≤ L := by
    intro w hw
    exact (hM w hw).trans hML
  refine ⟨L, hLpos.le, ?_⟩
  intro w hw w' hw'
  have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := f) (s := s) (𝕜 := ℂ)
    (fun z hz => (hf z (hsub hz)).differentiableAt) hderivBound
    (convex_closedBall _ _) hw' hw
  simpa [f] using hmean

private theorem fastCentral_clock_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (i : Fin 2) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius),
          ‖((fastChartData A).clock i).value w - ((fastChartData A).clock i).value w'‖ ≤
            L * ‖w - w'‖ := by
  let E := fastExtension D
  let Y := fastChartData A
  let s := Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ (Y.clock i).domain := by
    intro w hw
    have hw4 : w ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
    have h := κ.ball_inside hw4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at h
    fin_cases i
    · exact h.1.1.2
    · exact h.1.2
  let f : ComplexSpace n → ℂ := fun w => (Y.clock i).value w
  have hf : AnalyticOnNhd ℂ f (Y.clock i).domain := (Y.clock i).analytic
  have hderivCont : ContinuousOn (fderiv ℂ f) s := hf.fderiv.continuousOn.mono hsub
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hderivCont
  let L : ℝ := max M 0 + 1
  have hML : M ≤ L := by dsimp [L]; linarith [le_max_left M 0]
  have hLpos : 0 < L := by dsimp [L]; linarith [le_max_right M 0]
  have hderivBound : ∀ w ∈ s, ‖fderiv ℂ f w‖ ≤ L := by
    intro w hw
    exact (hM w hw).trans hML
  refine ⟨L, hLpos.le, ?_⟩
  intro w hw w' hw'
  have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := f) (s := s) (𝕜 := ℂ)
    (fun z hz => (hf z (hsub hz)).differentiableAt) hderivBound
    (convex_closedBall _ _) hw' hw
  simpa [f] using hmean

/- Proof sketch. As `fastPoint_motion` (`Weighted/Pending/FastPointMotion.lean`) and `mixedLatePoint_motion`
(`MixedLayers/Pending/MixedLatePointMotion.lean`): the clock remainders `((fastChartData A).clock i).value` are analytic on the ball of
radius `4 κ.radius` (`κ.ball_inside`), hence `Λ`-Lipschitz on the closed ball of radius `2 κ.radius`; with `ε₀ := min (κ.radius / 2) (1 / (4 (1 + Λ + Σ_l |c_l|)))`
(`c_l` the clock coefficients of both clocks) and `C₀` as in `fastPoint_motion`, `‖x - x₀‖ < ε₀ (C₀ W)^{-(m+1)}` moves the ordinary part by
`< ε₀ ≤ κ.radius` and, by `flagScaleVector_perturb`, every scale from node `j` on by `≤ ε₀`. Both clocks have zero coefficients below
their leading nodes, which are `≥ g.leadingNode 1 ≥ j` (`g.leading_before`, `g.primary_eq`, `g.dominant_earlier`), so each clock moves by
`≤ (Σ_l |c_l|) ε₀ + Λ ε₀ < 1/2`. -/
/-- On balls of radius `ε₀ (C₀ W)^{-(m+1)}` about points of the chart ball whose scales from a band `j ≤ i` on are `≤ W`, the ordinary
part stays in the doubled chart ball and the complex clocks move by less than `1/2`. Source: `08-mixed.tex:100–127,1140–1151`. -/
theorem fastCentral_ball_motion {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) :
    ∃ C₀ ε₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ ε₀ ≤ κ.radius ∧
      ∀ j ≤ g.leadingNode 1, ∀ W : ℝ, 1 ≤ W → ∀ x₀ : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
        (∀ l : Fin m, j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        ∀ x ∈ Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1)),
          complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) ∧
            dist ((fastChartData A).point x).1 ((fastChartData A).point x₀).1 < 1 / 2 := by
  choose Lb hLb using fun l : Fin m => fastCentral_background_lipschitz κ l
  choose Lc hLc using fun c : Fin 2 => fastCentral_clock_lipschitz κ c
  let Λ : ℝ := (∑ l : Fin m, Lb l) + ∑ c : Fin 2, Lc c
  have hLbSum : 0 ≤ ∑ l : Fin m, Lb l :=
    Finset.sum_nonneg fun l _ => (hLb l).1
  have hLcSum : 0 ≤ ∑ c : Fin 2, Lc c :=
    Finset.sum_nonneg fun c _ => (hLc c).1
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; linarith
  have hLbLe (l : Fin m) : Lb l ≤ Λ := by
    have hsingle : Lb l ≤ ∑ q : Fin m, Lb q :=
      Finset.single_le_sum (fun q _ => (hLb q).1) (Finset.mem_univ l)
    dsimp [Λ]
    linarith
  have hLcLe (c : Fin 2) : Lc c ≤ Λ := by
    have hsingle : Lc c ≤ ∑ q : Fin 2, Lc q :=
      Finset.single_le_sum (fun q _ => (hLc q).1) (Finset.mem_univ c)
    dsimp [Λ]
    linarith
  let ScClock : ℝ := ∑ c : Fin 2, ∑ l : Fin m,
    |clockCoefficients (A.clockExpression c) l|
  have hScClock : 0 ≤ ScClock := by positivity
  let ε₀ : ℝ := min (min (κ.radius / 2) (1 / (4 * (1 + Λ + ScClock)))) (1 / 2)
  have hε₀pos : 0 < ε₀ := by
    have hradius : 0 < κ.radius / 2 := div_pos κ.radius_pos (by norm_num)
    have hdenom : 0 < 4 * (1 + Λ + ScClock) := by positivity
    have hfrac : 0 < 1 / (4 * (1 + Λ + ScClock)) := one_div_pos.mpr hdenom
    dsimp [ε₀]
    exact lt_min (lt_min hradius hfrac) (by norm_num)
  have hε₀rad : ε₀ ≤ κ.radius := by
    dsimp [ε₀]
    calc
      min (min (κ.radius / 2) (1 / (4 * (1 + Λ + ScClock)))) (1 / 2) ≤
          min (κ.radius / 2) (1 / (4 * (1 + Λ + ScClock))) := min_le_left _ _
      _ ≤ κ.radius / 2 := min_le_left _ _
      _ ≤ κ.radius := by linarith [κ.radius_pos]
  have hε₀halfRadius : ε₀ ≤ κ.radius / 2 := by
    dsimp [ε₀]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₀half : ε₀ ≤ 1 / 2 := by
    dsimp [ε₀]
    exact min_le_right _ _
  have hε₀small : ε₀ ≤ 1 / (4 * (1 + Λ + ScClock)) := by
    dsimp [ε₀]
    exact (min_le_left _ _).trans (min_le_right _ _)
  let Sc : ℝ := ∑ i : Fin m, ∑ q : Fin m, |F.coefficient i q|
  have hSc : 0 ≤ Sc := by positivity
  let C₀ : ℝ := max 1 (max (Λ + 1) (4 * (1 + Sc)))
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  have hC₀Λ : Λ + 1 ≤ C₀ :=
    (le_max_left (Λ + 1) (4 * (1 + Sc))).trans (le_max_right 1 (max (Λ + 1) (4 * (1 + Sc))))
  have hC₀Sc : 4 * (1 + Sc) ≤ C₀ :=
    (le_max_right (Λ + 1) (4 * (1 + Sc))).trans (le_max_right 1 (max (Λ + 1) (4 * (1 + Sc))))
  refine ⟨C₀, ε₀, hC₀, hε₀pos, hε₀rad, ?_⟩
  intro j hj W hW x₀ hx₀ hscales x hx
  change j ≤ (g.leadingNode 1).val at hj
  have h10 : g.leadingNode 1 < g.leadingNode 0 := by
    simpa [otherMixedClock] using g.dominant_earlier
  have hj0 : j ≤ (g.leadingNode 0).val := by
    exact le_trans hj (le_of_lt (by simpa only [Fin.lt_def] using h10))
  have hjltm : j < m := lt_of_le_of_lt hj (g.leadingNode 1).isLt
  let jFin : Fin m := ⟨j, hjltm⟩
  have hjnode (c : Fin 2) : j ≤ (g.leadingNode c).val := by
    fin_cases c
    · exact hj0
    · exact hj
  have hcoefzero (c : Fin 2) (l : Fin m) (hlj : l.val < j) :
      clockCoefficients (A.clockExpression c) l = 0 := by
    have hlead := hjnode c
    have hltNat : l.val < (g.leadingNode c).val := by omega
    have hlt : l < g.leadingNode c := by
      simpa only [Fin.lt_def] using hltNat
    rw [g.primary_eq c]
    exact g.leading_before c l hlt
  have hdist : ‖x - x₀‖ < ε₀ / (C₀ * W) ^ (m + 1) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hCW : 1 ≤ C₀ * W := by nlinarith [hC₀, hW]
  have hCWpos : 0 < C₀ * W := lt_of_lt_of_le zero_lt_one hCW
  have hdenompos : 0 < (C₀ * W) ^ (m + 1) := by positivity
  have hdenomone : 1 ≤ (C₀ * W) ^ (m + 1) := one_le_pow₀ hCW
  have hradle : ε₀ / (C₀ * W) ^ (m + 1) ≤ ε₀ := by
    rw [div_le_iff₀ hdenompos]
    nlinarith [hε₀pos, hdenomone]
  have hordproj :
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - x₀))).mpr
    intro q
    simpa [complexOrdinaryPart, Pi.sub_apply] using
      (norm_le_pi_norm (x - x₀) (Fin.castAdd k q))
  have hfreex (t : Fin k) :
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ ‖x - x₀‖ := by
    simpa [complexFreePart, Pi.sub_apply] using
      (norm_le_pi_norm (x - x₀) (Fin.natAdd n t))
  have hordmove :
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < ε₀ :=
    hordproj.trans_lt (hdist.trans_le hradle)
  have hx₀dist :
      dist (complexOrdinaryPart x₀) (fun i => (b i : ℂ)) < κ.radius :=
    Metric.mem_ball.mp hx₀
  have hOrdinaryBall :
      complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) := by
    apply Metric.mem_ball.mpr
    have horddist : dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) < ε₀ := by
      simpa only [dist_eq_norm] using hordmove
    calc
      dist (complexOrdinaryPart x) (fun i => (b i : ℂ)) ≤
          dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) +
            dist (complexOrdinaryPart x₀) (fun i => (b i : ℂ)) := dist_triangle _ _ _
      _ < ε₀ + κ.radius := add_lt_add horddist hx₀dist
      _ ≤ κ.radius / 2 + κ.radius := add_le_add hε₀halfRadius le_rfl
      _ < 2 * κ.radius := by linarith [κ.radius_pos]
  have hxclosed : complexOrdinaryPart x ∈
      Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.mem_closedBall.mpr (Metric.mem_ball.mp hOrdinaryBall).le
  have hx₀closed : complexOrdinaryPart x₀ ∈
      Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.mem_closedBall.mpr (le_trans hx₀dist.le (by linarith [κ.radius_pos]))
  let d : ℝ := ‖x - x₀‖
  have hdnonneg : 0 ≤ d := by positivity
  let δ : ℝ := (Λ + 1) * d
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hB : ∀ l : Fin m,
      ‖(fastExtension D).background (complexOrdinaryPart x) l -
        (fastExtension D).background (complexOrdinaryPart x₀) l‖ ≤ δ := by
    intro l
    have hlip := (hLb l).2 (complexOrdinaryPart x) hxclosed
      (complexOrdinaryPart x₀) hx₀closed
    calc
      ‖(fastExtension D).background (complexOrdinaryPart x) l -
          (fastExtension D).background (complexOrdinaryPart x₀) l‖ ≤
          Lb l * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hlip
      _ ≤ Lb l * d := mul_le_mul_of_nonneg_left hordproj (hLb l).1
      _ ≤ Λ * d := mul_le_mul_of_nonneg_right (hLbLe l) hdnonneg
      _ ≤ δ := by dsimp [δ]; nlinarith [hΛ, hdnonneg]
  have hX : ∀ t : Fin k, jFin ≤ F.freeNode t →
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ δ := by
    intro t _
    have h := hfreex t
    dsimp [δ, d]
    nlinarith [hΛ, norm_nonneg (x - x₀)]
  have hZ : ∀ l : Fin m, jFin ≤ l →
      ‖flagScaleVector F ((fastExtension D).background (complexOrdinaryPart x₀))
            (complexFreePart x₀) l‖ ≤ W := by
    intro l hl
    have hlNat : j ≤ l.val := by change j ≤ l.val at hl; exact hl
    simpa [flagScales] using hscales l hlNat
  have hQ : 4 * (1 + Sc) * W ≤ C₀ * W := by
    exact mul_le_mul_of_nonneg_right hC₀Sc (by linarith [hW])
  have hLambdaQ : Λ + 1 ≤ C₀ * W := by
    exact le_trans hC₀Λ (by nlinarith [hC₀, hW])
  have hscaled : d * (C₀ * W) ^ (m + 1) < ε₀ := by
    have hd' : d < ε₀ / (C₀ * W) ^ (m + 1) := by
      simpa [d] using hdist
    exact (lt_div_iff₀ hdenompos).mp hd'
  have hQpow : (4 * (1 + Sc) * W) ^ m ≤ (C₀ * W) ^ m :=
    pow_le_pow_left₀ (by positivity) hQ m
  have hscaleSmall : δ * (4 * (1 + Sc) * W) ^ m ≤ ε₀ := by
    have hmul : δ * (4 * (1 + Sc) * W) ^ m ≤ d * (C₀ * W) ^ (m + 1) := by
      calc
        δ * (4 * (1 + Sc) * W) ^ m ≤ δ * (C₀ * W) ^ m :=
          mul_le_mul_of_nonneg_left hQpow hδ
        _ = (Λ + 1) * d * (C₀ * W) ^ m := by simp [δ]
        _ = ((Λ + 1) * d) * (C₀ * W) ^ m := by ring
        _ ≤ ((C₀ * W) * d) * (C₀ * W) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hLambdaQ hdnonneg)
            (pow_nonneg (le_of_lt hCWpos) m)
        _ = (C₀ * W) * d * (C₀ * W) ^ m := by ring
        _ = d * (C₀ * W) ^ (m + 1) := by rw [pow_succ]; ring
    exact (hmul.trans_lt hscaled).le
  have hsmall : δ * (4 * (1 + Sc) * W) ^ m ≤ 1 := by
    exact hscaleSmall.trans (by linarith [hε₀half])
  have hpert := fast_flagScaleVector_perturb F jFin hW hδ hZ hB hX hsmall
  have hscaleMove : ∀ l : Fin m, jFin ≤ l →
      ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ ε₀ := by
    intro l hl
    have h := hpert l hl
    calc
      ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤
          δ * (4 * (1 + Sc) * W) ^ m := by simpa [flagScales] using h
      _ ≤ ε₀ := hscaleSmall
  have hcoeffsum (c : Fin 2) :
      ∑ l : Fin m, |clockCoefficients (A.clockExpression c) l| ≤ ScClock := by
    dsimp [ScClock]
    exact Finset.single_le_sum
      (f := fun q : Fin 2 => ∑ l : Fin m, |clockCoefficients (A.clockExpression q) l|)
      (fun q _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ c)
  have hclock (c : Fin 2) :
      ‖flagComplexClock (fastExtension D) (A.clockExpression c)
          ((fastChartData A).clock c) x -
        flagComplexClock (fastExtension D) (A.clockExpression c)
          ((fastChartData A).clock c) x₀‖ < 1 / 2 := by
    have hsumdiff :
        (∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
            flagScales (fastExtension D) x l) -
          (∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
            flagScales (fastExtension D) x₀ l) =
          ∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
            (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring
    have hsum :
        ‖(∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
              flagScales (fastExtension D) x l) -
            (∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
              flagScales (fastExtension D) x₀ l)‖ ≤
          ScClock * ε₀ := by
      rw [hsumdiff]
      calc
        ‖∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
              (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ ≤
            ∑ l : Fin m, ‖(clockCoefficients (A.clockExpression c) l : ℂ) *
              (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ :=
                norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |clockCoefficients (A.clockExpression c) l| * ε₀ := by
          apply Finset.sum_le_sum
          intro l _
          by_cases hlj : l.val < j
          · simp [hcoefzero c l hlj]
          · have hlNat : j ≤ l.val := Nat.le_of_not_lt hlj
            have hlFin : jFin ≤ l := by change j ≤ l.val; exact hlNat
            calc
              ‖(clockCoefficients (A.clockExpression c) l : ℂ) *
                  (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ =
                |clockCoefficients (A.clockExpression c) l| *
                  ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ := by
                    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ |clockCoefficients (A.clockExpression c) l| * ε₀ :=
                mul_le_mul_of_nonneg_left (hscaleMove l hlFin) (abs_nonneg _)
        _ = (∑ l : Fin m, |clockCoefficients (A.clockExpression c) l|) * ε₀ := by
          rw [← Finset.sum_mul]
        _ ≤ ScClock * ε₀ :=
          mul_le_mul_of_nonneg_right (hcoeffsum c) hε₀pos.le
    have hrem :
        ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
          ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ ≤ Λ * ε₀ := by
      have hlip := (hLc c).2 (complexOrdinaryPart x) hxclosed
        (complexOrdinaryPart x₀) hx₀closed
      calc
        ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
            ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ ≤
            Lc c * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hlip
        _ ≤ Lc c * ε₀ := mul_le_mul_of_nonneg_left hordmove.le (hLc c).1
        _ ≤ Λ * ε₀ := mul_le_mul_of_nonneg_right (hLcLe c) hε₀pos.le
    have hdecomp :
        flagComplexClock (fastExtension D) (A.clockExpression c)
            ((fastChartData A).clock c) x -
          flagComplexClock (fastExtension D) (A.clockExpression c)
            ((fastChartData A).clock c) x₀ =
          ((∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
                flagScales (fastExtension D) x l) -
            (∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
                flagScales (fastExtension D) x₀ l)) +
          (((fastChartData A).clock c).value (complexOrdinaryPart x) -
            ((fastChartData A).clock c).value (complexOrdinaryPart x₀)) := by
      simp only [flagComplexClock]
      abel
    have htotal :
        ‖flagComplexClock (fastExtension D) (A.clockExpression c)
            ((fastChartData A).clock c) x -
          flagComplexClock (fastExtension D) (A.clockExpression c)
            ((fastChartData A).clock c) x₀‖ ≤ (ScClock + Λ) * ε₀ := by
      rw [hdecomp]
      calc
        ‖(∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
                flagScales (fastExtension D) x l) -
            (∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
                flagScales (fastExtension D) x₀ l) +
            (((fastChartData A).clock c).value (complexOrdinaryPart x) -
              ((fastChartData A).clock c).value (complexOrdinaryPart x₀))‖ ≤
          ‖(∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
                flagScales (fastExtension D) x l) -
            (∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
                flagScales (fastExtension D) x₀ l)‖ +
          ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
            ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ := norm_add_le _ _
        _ ≤ ScClock * ε₀ + Λ * ε₀ := add_le_add hsum hrem
        _ = (ScClock + Λ) * ε₀ := by ring
    have hfraction : (ScClock + Λ) * ε₀ ≤ 1 / 4 := by
      have hnonneg : 0 ≤ ScClock + Λ := add_nonneg hScClock hΛ
      have hden : 0 < 4 * (1 + Λ + ScClock) := by positivity
      calc
        (ScClock + Λ) * ε₀ ≤
            (ScClock + Λ) * (1 / (4 * (1 + Λ + ScClock))) :=
          mul_le_mul_of_nonneg_left hε₀small hnonneg
        _ = (ScClock + Λ) / (4 * (1 + Λ + ScClock)) := by simp [div_eq_mul_inv]
        _ ≤ 1 / 4 := by
          rw [div_le_iff₀ hden]
          nlinarith [hScClock, hΛ]
    exact lt_of_le_of_lt htotal (by norm_num; linarith)
  have hpair :
      ‖((fastChartData A).point x).1 - ((fastChartData A).point x₀).1‖ < 1 / 2 := by
    change max
      ‖flagComplexClock (fastExtension D) (A.clockExpression 0)
          ((fastChartData A).clock 0) x -
        flagComplexClock (fastExtension D) (A.clockExpression 0)
          ((fastChartData A).clock 0) x₀‖
      ‖flagComplexClock (fastExtension D) (A.clockExpression 1)
          ((fastChartData A).clock 1) x -
        flagComplexClock (fastExtension D) (A.clockExpression 1)
          ((fastChartData A).clock 1) x₀‖ < 1 / 2
    exact max_lt (hclock 0) (hclock 1)
  exact ⟨hOrdinaryBall, by simpa only [dist_eq_norm] using hpair⟩

end Hilbert16.MixedLayers
