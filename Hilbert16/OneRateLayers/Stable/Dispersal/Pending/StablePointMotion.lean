import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.LayerPointMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The passage point moves little on small balls around a test input

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem flagScaleStep_iterate_stable_local (F : FlagSignature m k)
    (Bg : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F Bg X)^[d + 1] 0 i = (flagScaleStep F Bg X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagScaleStep F Bg X
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagScaleStep F Bg X (T^[d + 1] 0) i =
        flagScaleStep F Bg X (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + Bg i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · simp [F.triangular i j hji]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

private theorem flagScaleVector_dependent_local (F : FlagSignature m k)
    (Bg : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F Bg X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F Bg X j + Bg i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F Bg X)^[m + 1] 0 j = (flagScaleStep F Bg X)^[m] 0 j := by
    intro j
    exact flagScaleStep_iterate_stable_local F Bg X m j (by omega)
  have hfixed : flagScaleStep F Bg X (flagScaleVector F Bg X) =
      flagScaleVector F Bg X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm

private theorem complex_norm_exp_sub_one_le_two (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  have hTaylor := Complex.norm_exp_sub_one_sub_id_le hz
  have htriangle : ‖Complex.exp z - 1‖ ≤ ‖z‖ + ‖Complex.exp z - 1 - z‖ := by
    have heq : Complex.exp z - 1 = z + (Complex.exp z - 1 - z) := by ring
    calc
      ‖Complex.exp z - 1‖ = ‖z + (Complex.exp z - 1 - z)‖ := congrArg norm heq
      _ ≤ ‖z‖ + ‖Complex.exp z - 1 - z‖ := norm_add_le _ _
  have hz2 : ‖z‖ ^ 2 ≤ ‖z‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hz (norm_nonneg z)]
  calc
    ‖Complex.exp z - 1‖ ≤ ‖z‖ + ‖Complex.exp z - 1 - z‖ := htriangle
    _ ≤ ‖z‖ + ‖z‖ ^ 2 := by linarith
    _ ≤ 2 * ‖z‖ := by nlinarith

private theorem complex_exp_diff_le {u v : ℂ} (h : ‖u - v‖ ≤ 1) :
    ‖Complex.exp u - Complex.exp v‖ ≤ 2 * ‖Complex.exp v‖ * ‖u - v‖ := by
  have hu : u = v + (u - v) := by abel
  have hexp : Complex.exp u = Complex.exp v * Complex.exp (u - v) := by
    calc
      Complex.exp u = Complex.exp (v + (u - v)) := congrArg Complex.exp hu
      _ = Complex.exp v * Complex.exp (u - v) := Complex.exp_add _ _
  calc
    ‖Complex.exp u - Complex.exp v‖ =
        ‖Complex.exp v * (Complex.exp (u - v) - 1)‖ := by rw [hexp]; congr 1 <;> ring
    _ = ‖Complex.exp v‖ * ‖Complex.exp (u - v) - 1‖ := norm_mul _ _
    _ ≤ 2 * ‖Complex.exp v‖ * ‖u - v‖ := by
      have hstep := mul_le_mul_of_nonneg_left
        (complex_norm_exp_sub_one_le_two (u - v) h) (norm_nonneg (Complex.exp v))
      nlinarith

private theorem flagScaleVector_perturb_local (F : FlagSignature m k) (j : Fin m)
    {Bg Bg' : ComplexSpace m} {X X' : ComplexSpace k} {W δ : ℝ}
    (hW : 1 ≤ W) (hδ : 0 ≤ δ)
    (hZ : ∀ l, j ≤ l → ‖flagScaleVector F Bg X l‖ ≤ W)
    (hBg : ∀ l, ‖Bg' l - Bg l‖ ≤ δ)
    (hX : ∀ l, j ≤ F.freeNode l → ‖X' l - X l‖ ≤ δ)
    (hsmall : δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m ≤ 1) :
    ∀ l, j ≤ l → ‖flagScaleVector F Bg' X' l - flagScaleVector F Bg X l‖ ≤
      δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ (m - l.val) := by
  classical
  let Sc : ℝ := ∑ i, ∑ l, |F.coefficient i l|
  let Q : ℝ := 4 * (1 + Sc) * W
  have hcoeff : 0 ≤ ∑ i, ∑ l, |F.coefficient i l| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSc : 0 ≤ Sc := by exact hcoeff
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith
  have hQcoeff : (1 + ∑ i, ∑ l, |F.coefficient i l|) ≤ Q := by
    dsimp [Q]
    nlinarith
  have hfixedBg : flagScaleStep F Bg X (flagScaleVector F Bg X) =
      flagScaleVector F Bg X := by
    have hstable : ∀ l : Fin m,
        (flagScaleStep F Bg X)^[m + 1] 0 l = (flagScaleStep F Bg X)^[m] 0 l := by
      intro l
      exact flagScaleStep_iterate_stable_local F Bg X m l (by omega)
    funext l
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable l
  have hfixedBg' : flagScaleStep F Bg' X' (flagScaleVector F Bg' X') =
      flagScaleVector F Bg' X' := by
    have hstable : ∀ l : Fin m,
        (flagScaleStep F Bg' X')^[m + 1] 0 l = (flagScaleStep F Bg' X')^[m] 0 l := by
      intro l
      exact flagScaleStep_iterate_stable_local F Bg' X' m l (by omega)
    funext l
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable l
  have hbound : ∀ μ : ℕ, ∀ l : Fin m, m - l.val = μ → j ≤ l →
      ‖flagScaleVector F Bg' X' l - flagScaleVector F Bg X l‖ ≤ δ * Q ^ μ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro l hμ hjl
      by_cases hfree : l ∈ Set.range F.freeNode
      · let q : Fin k := Classical.choose hfree
        have hq : F.freeNode q = l := by simpa [q] using Classical.choose_spec hfree
        have hchoose : Classical.choose hfree = q := by
          apply F.freeNode.injective
          calc
            F.freeNode (Classical.choose hfree) = l := Classical.choose_spec hfree
            _ = F.freeNode q := hq.symm
        have hfixed₁ := congrFun hfixedBg l
        have hfixed₂ := congrFun hfixedBg' l
        have hv₁ : flagScaleVector F Bg X l = X q := by
          simpa [flagScaleStep, hfree, hchoose] using hfixed₁.symm
        have hv₂ : flagScaleVector F Bg' X' l = X' q := by
          simpa [flagScaleStep, hfree, hchoose] using hfixed₂.symm
        have hdiff : flagScaleVector F Bg' X' l - flagScaleVector F Bg X l = X' q - X q := by
          rw [hv₂, hv₁]
        rw [hdiff]
        have hXq := hX q (by simpa [hq] using hjl)
        have hpow : 1 ≤ Q ^ μ := one_le_pow₀ hQ
        calc
          ‖X' q - X q‖ ≤ δ := hXq
          _ ≤ δ * Q ^ μ := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hpow)]
      · have hfree : l ∉ Set.range F.freeNode := hfree
        have hz₁ := flagScaleVector_dependent_local F Bg X hfree
        have hz₂ := flagScaleVector_dependent_local F Bg' X' hfree
        let u : ℂ := ∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg' X' q + Bg' l
        let v : ℂ := ∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg X q + Bg l
        let Δ : ℂ := u - v
        have hΔ : Δ =
            (∑ q, (F.coefficient l q : ℂ) *
              (flagScaleVector F Bg' X' q - flagScaleVector F Bg X q)) + (Bg' l - Bg l) := by
          dsimp [Δ, u, v]
          calc
            (∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg' X' q + Bg' l) -
                (∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg X q + Bg l) =
              ((∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg' X' q) -
                (∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg X q)) + (Bg' l - Bg l) := by abel
            _ = _ := by
              congr 1
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro q _
              ring
        have hmeasure : 1 ≤ μ := by rw [← hμ]; omega
        have hpowOne : 1 ≤ Q ^ (μ - 1) := one_le_pow₀ hQ
        have hdeltaSmall : δ ≤ δ * Q ^ (μ - 1) := by
          nlinarith [mul_nonneg hδ (sub_nonneg.mpr hpowOne)]
        have hrow : ∑ q, |F.coefficient l q| ≤ Sc := by
          dsimp [Sc]
          exact Finset.single_le_sum
            (f := fun i => ∑ q, |F.coefficient i q|)
            (fun i hi => Finset.sum_nonneg (fun q hq => abs_nonneg (F.coefficient i q)))
            (Finset.mem_univ l)
        have hsum :
            ∑ q, |F.coefficient l q| *
              ‖flagScaleVector F Bg' X' q - flagScaleVector F Bg X q‖ ≤
              Sc * (δ * Q ^ (μ - 1)) := by
          calc
            _ ≤ ∑ q, |F.coefficient l q| * (δ * Q ^ (μ - 1)) := by
              apply Finset.sum_le_sum
              intro q _
              by_cases hzero : F.coefficient l q = 0
              · simp [hzero]
              · have hlt : l.val < q.val := by
                  by_contra hn
                  have hle : q.val ≤ l.val := Nat.le_of_not_gt hn
                  exact hzero (F.triangular l q (Fin.le_iff_val_le_val.mpr hle))
                have hqj : j ≤ q := le_trans hjl (Fin.le_iff_val_le_val.mpr hlt.le)
                have hmeasure' : m - q.val < μ := by rw [← hμ]; omega
                have hrec := ih (m - q.val) hmeasure' q rfl hqj
                have hpow : Q ^ (m - q.val) ≤ Q ^ (μ - 1) := by
                  apply pow_le_pow_right₀ hQ
                  rw [← hμ]
                  omega
                have hrec' :
                    ‖flagScaleVector F Bg' X' q - flagScaleVector F Bg X q‖ ≤
                      δ * Q ^ (μ - 1) := by
                  exact hrec.trans (mul_le_mul_of_nonneg_left hpow hδ)
                exact mul_le_mul_of_nonneg_left hrec' (abs_nonneg _)
            _ = (∑ q, |F.coefficient l q|) * (δ * Q ^ (μ - 1)) := by rw [Finset.sum_mul]
            _ ≤ Sc * (δ * Q ^ (μ - 1)) :=
              mul_le_mul_of_nonneg_right hrow (by positivity)
        have hnormSum :
            ‖∑ q, (F.coefficient l q : ℂ) *
                (flagScaleVector F Bg' X' q - flagScaleVector F Bg X q)‖ ≤
              ∑ q, |F.coefficient l q| *
                ‖flagScaleVector F Bg' X' q - flagScaleVector F Bg X q‖ := by
          calc
            _ ≤ ∑ q, ‖(F.coefficient l q : ℂ) *
                (flagScaleVector F Bg' X' q - flagScaleVector F Bg X q)‖ := norm_sum_le _ _
            _ = _ := by
              apply Finset.sum_congr rfl
              intro q _
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hdeltaNorm : ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ (μ - 1)) := by
          calc
            ‖Δ‖ = ‖(∑ q, (F.coefficient l q : ℂ) *
                (flagScaleVector F Bg' X' q - flagScaleVector F Bg X q)) +
                  (Bg' l - Bg l)‖ := by rw [hΔ]
            _ ≤ ‖∑ q, (F.coefficient l q : ℂ) *
                (flagScaleVector F Bg' X' q - flagScaleVector F Bg X q)‖ +
                  ‖Bg' l - Bg l‖ := norm_add_le _ _
            _ ≤ (∑ q, |F.coefficient l q| *
                ‖flagScaleVector F Bg' X' q - flagScaleVector F Bg X q‖) + δ :=
                  add_le_add hnormSum (hBg l)
            _ ≤ Sc * (δ * Q ^ (μ - 1)) + δ := add_le_add hsum le_rfl
            _ ≤ (1 + Sc) * (δ * Q ^ (μ - 1)) := by nlinarith [hdeltaSmall]
        have hpow : Q ^ (μ - 1) * Q = Q ^ μ := by
          rw [← pow_succ]
          congr 1
          omega
        have hdeltaQ : ‖Δ‖ ≤ δ * Q ^ μ := by
          calc
            ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ (μ - 1)) := hdeltaNorm
            _ ≤ Q * (δ * Q ^ (μ - 1)) :=
              mul_le_mul_of_nonneg_right hQcoeff (by positivity)
            _ = δ * Q ^ μ := by
              calc
                Q * (δ * Q ^ (μ - 1)) = δ * (Q ^ (μ - 1) * Q) := by ring
                _ = δ * Q ^ μ := by rw [hpow]
        have hμm : μ ≤ m := by rw [← hμ]; omega
        have hpowμm : Q ^ μ ≤ Q ^ m := by exact pow_le_pow_right₀ hQ hμm
        have hsmallQ : δ * Q ^ m ≤ 1 := by simpa [Q, Sc] using hsmall
        have hnormΔ : ‖Δ‖ ≤ 1 :=
          hdeltaQ.trans ((mul_le_mul_of_nonneg_left hpowμm hδ).trans hsmallQ)
        have hExp :
            ‖flagScaleVector F Bg' X' l - flagScaleVector F Bg X l‖ ≤
              2 * W * ‖Δ‖ := by
          have hv₁ : flagScaleVector F Bg X l = Complex.exp v := by simpa [v] using hz₁
          have hv₂ : flagScaleVector F Bg' X' l = Complex.exp u := by simpa [u] using hz₂
          calc
            ‖flagScaleVector F Bg' X' l - flagScaleVector F Bg X l‖ =
                ‖Complex.exp u - Complex.exp v‖ := by rw [hv₂, hv₁]
            _ ≤ 2 * ‖Complex.exp v‖ * ‖u - v‖ := complex_exp_diff_le (by simpa [Δ] using hnormΔ)
            _ = 2 * ‖flagScaleVector F Bg X l‖ * ‖Δ‖ := by rw [hv₁]
            _ ≤ 2 * W * ‖Δ‖ := by gcongr; exact hZ l hjl
        have hQlarge : 2 * W * (1 + Sc) ≤ Q := by
          dsimp [Q]
          nlinarith [hW, hSc]
        calc
          ‖flagScaleVector F Bg' X' l - flagScaleVector F Bg X l‖ ≤ 2 * W * ‖Δ‖ := hExp
          _ ≤ 2 * W * ((1 + Sc) * (δ * Q ^ (μ - 1))) :=
            mul_le_mul_of_nonneg_left hdeltaNorm (by positivity)
          _ ≤ Q * (δ * Q ^ (μ - 1)) := by
            calc
              2 * W * ((1 + Sc) * (δ * Q ^ (μ - 1))) =
                  (2 * W * (1 + Sc)) * (δ * Q ^ (μ - 1)) := by ring
              _ ≤ Q * (δ * Q ^ (μ - 1)) :=
                mul_le_mul_of_nonneg_right hQlarge (by positivity)
          _ = δ * Q ^ μ := by
            calc
              Q * (δ * Q ^ (μ - 1)) = δ * (Q ^ (μ - 1) * Q) := by ring
              _ = δ * Q ^ μ := by rw [hpow]
  intro l hjl
  have hμ : m - l.val = m - l.val := rfl
  simpa [Q] using hbound (m - l.val) l hμ hjl

private theorem analytic_lipschitz_on_ball {d : ℕ} {f : ComplexSpace d → ℂ}
    (c : ComplexSpace d) {ρ : ℝ} (hρ : 0 < ρ)
    (hana : AnalyticOnNhd ℂ f (Metric.ball c (4 * ρ))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.ball c (2 * ρ), ∀ y ∈ Metric.ball c (2 * ρ),
      ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  have hanaR : AnalyticOnNhd ℝ f (Metric.ball c (4 * ρ)) :=
    AnalyticOnNhd.restrictScalars (𝕜 := ℝ) hana
  have hderiv : AnalyticOnNhd ℝ (fderiv ℝ f) (Metric.ball c (4 * ρ)) := hanaR.fderiv
  have hsub : Metric.closedBall c (3 * ρ) ⊆ Metric.ball c (4 * ρ) := by
    intro z hz
    have hdist : dist z c ≤ 3 * ρ := Metric.mem_closedBall.mp hz
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hdist (by nlinarith [hρ]))
  have hcompact : IsCompact (Metric.closedBall c (3 * ρ)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn (hderiv.continuousOn.mono hsub)
  let L := max 0 M
  have hL : 0 ≤ L := le_max_left _ _
  have hderivBound : ∀ w ∈ Metric.ball c (2 * ρ), ‖fderiv ℝ f w‖ ≤ L := by
    intro w hw
    have hw3 : w ∈ Metric.closedBall c (3 * ρ) := by
      apply Metric.mem_closedBall.mpr
      exact (Metric.mem_ball.mp hw).le.trans (by nlinarith [hρ])
    exact (hM w hw3).trans (le_max_right _ _)
  have hdiff : ∀ w ∈ Metric.ball c (2 * ρ), DifferentiableAt ℝ f w := by
    intro w hw
    have hw4 : w ∈ Metric.ball c (4 * ρ) :=
      Metric.ball_subset_ball (by nlinarith [hρ]) hw
    exact (hanaR.differentiableOn w hw4).differentiableAt (Metric.isOpen_ball.mem_nhds hw4)
  refine ⟨L, hL, ?_⟩
  intro x hx y hy
  have hmv := (convex_ball c (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le hdiff hderivBound hy hx
  have hdist : dist y x = ‖y - x‖ := dist_eq_norm _ _
  simpa [hdist, norm_sub_rev] using hmv

set_option maxHeartbeats 1000000 in
/- Proof sketch. Let `ρ := stableChartRadius A`, `E₀ := stableBaseExtension D`, `Y₀ := stableBaseChartData A`; `ball (complexify b) (4ρ) ⊆ Y₀.ordinaryDomain` (`ball_stableChartRadius`). Lipschitz constants on `ball (complexify b) (2ρ)` (own lemma): an analytic function on the open `ball (complexify b) (4ρ)` is bounded on the compact `closedBall (complexify b) (3ρ)`, so by Cauchy its derivative is bounded on `ball (complexify b) (2ρ)` (e.g. `complexIndependentJet_bound_of_ball` for single slots), and by the mean value inequality on the convex ball (`Convex.norm_image_sub_le_of_norm_fderiv_le`) it is Lipschitz there: `Lb` for `w ↦ E₀.background w l` (all `l`), `Lc` for `Y₀.clock.value`, `Ld` for `w ↦ stableBoundedPointAt Y₀ w` (finitely many `Y₀.bounded j`, linear `stableComplexLayout`). Let `Sc := ∑ i, ∑ l, |F.coefficient i l|`, `Sk := ∑ l, |clockCoefficients (A.clockExpression 0) l|`. Choose `C₀ ≥ 1` with `C₀ ≥ 1/ρ`, `C₀ ≥ 4 (1 + Sc) * 4 (1 + Lb)`, `C₀ ≥ 8 (Sk + Lc + 1)`, `C₀ ≥ 2 Ld / δ + 1`. For `r := 1 / (C₀ W)^(m+1) ≤ 1/C₀ ≤ ρ`: `‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ < r` (`norm_le_pi_norm`), so the ordinary part lies in `ball (complexify b) (2ρ) ⊆ Y₀.ordinaryDomain`. Backgrounds move by `≤ Lb r`, free coordinates by `≤ r`; `flagScaleVector_perturb F j` with `δ' := (1 + Lb) r` (`hsmall`: `δ' Q^m ≤ (1+Lb)/(C₀ W) · (4(1+Sc)/C₀)^m ≤ 1`) gives scale changes `≤ δ' Q^m ≤ 1/(4 C₀)` at nodes `≥ j`. The clock is `∑ l, c l * flagScales E₀ x l + Y₀.clock.value (ord x)` (`StableChartData.point`, `flagComplexClock`), and `c l = 0` for `l < j`: by `stable_clock_primary A`, `clockCoefficients (A.clockExpression 0) = (stablePrimary A).coefficient`, which vanishes below `stableLeadNode A` (`(stablePrimary A).positive_leading.choose_spec.2`) and `j ≤ stableLeadNode A`. So the clock moves by `≤ Sk/(4 C₀) + Lc r < 1/2`; the bounded point moves by `≤ Ld r < δ`. -/
/-- On complex balls of radius `(C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the restricted ball and whose scales from node `j` on are bounded by `W`, the ordinary part stays in the unrestricted chart data, the stable clock moves by less than `1/2` when `j` is at most the leading node, and the bounded arguments move by less than `δ`. -/
theorem stablePoint_motion {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ j : Fin m, j ≤ stableLeadNode A → ∀ W : ℝ, 1 ≤ W →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (stableChartRadius A) →
        (∀ l, j ≤ l → ‖flagScales (stableBaseExtension D) x₀ l‖ ≤ W) →
        ‖x - x₀‖ < 1 / (C₀ * W) ^ (m + 1) →
        complexOrdinaryPart x ∈ (stableBaseChartData A).ordinaryDomain ∧
        ‖((stableBaseChartData A).point x).1 - ((stableBaseChartData A).point x₀).1‖ < 1 / 2 ∧
        ‖((stableBaseChartData A).point x).2 - ((stableBaseChartData A).point x₀).2‖ < δ := by
  classical
  let ρ : ℝ := stableChartRadius A
  let E₀ : FlagChartExtension D := stableBaseExtension D
  let Y₀ : StableChartData A E₀ := stableBaseChartData A
  have hρ : 0 < ρ := by simpa [ρ] using stableChartRadius_pos A
  have hball4 : Metric.ball (complexify b) (4 * ρ) ⊆ Y₀.ordinaryDomain := by
    simpa [ρ, Y₀, E₀] using ball_stableChartRadius A
  have hBgAnalytic (l : Fin m) :
      AnalyticOnNhd ℂ (fun w => E₀.background w l) (Metric.ball (complexify b) (4 * ρ)) := by
    intro w hw
    exact E₀.background_analytic l w (hball4 hw).1.1
  have hBgLipData : ∀ l : Fin m, ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.ball (complexify b) (2 * ρ), ∀ w₀ ∈ Metric.ball (complexify b) (2 * ρ),
        ‖E₀.background w l - E₀.background w₀ l‖ ≤ L * ‖w - w₀‖ := by
    intro l
    obtain ⟨L, hL, hLip⟩ := analytic_lipschitz_on_ball (complexify b) hρ (hBgAnalytic l)
    exact ⟨L, hL, fun w hw w₀ hw₀ => hLip w₀ hw₀ w hw⟩
  choose Lbg hLbg using hBgLipData
  let Lb : ℝ := ∑ l : Fin m, Lbg l
  have hLb : 0 ≤ Lb := by
    dsimp [Lb]
    exact Finset.sum_nonneg fun l _ => (hLbg l).1
  have hBgLip : ∀ l : Fin m, ∀ w ∈ Metric.ball (complexify b) (2 * ρ),
      ∀ w₀ ∈ Metric.ball (complexify b) (2 * ρ),
        ‖E₀.background w l - E₀.background w₀ l‖ ≤ Lb * ‖w - w₀‖ := by
    intro l w hw w₀ hw₀
    have hrow : Lbg l ≤ Lb := by
      dsimp [Lb]
      exact Finset.single_le_sum (fun q _ => (hLbg q).1) (Finset.mem_univ l)
    exact ((hLbg l).2 w hw w₀ hw₀).trans
      (mul_le_mul_of_nonneg_right hrow (norm_nonneg _))
  have hClockAnalytic :
      AnalyticOnNhd ℂ Y₀.clock.value (Metric.ball (complexify b) (4 * ρ)) := by
    intro w hw
    exact Y₀.clock.analytic w (hball4 hw).1.2
  obtain ⟨Lc, hLc, hClockLip⟩ := analytic_lipschitz_on_ball
    (complexify b) hρ hClockAnalytic
  have hBoundAnalytic (i : Fin a) :
      AnalyticOnNhd ℂ (fun w => (Y₀.bounded i).value w)
        (Metric.ball (complexify b) (4 * ρ)) := by
    intro w hw
    exact (Y₀.bounded i).analytic w (Set.mem_iInter.mp (hball4 hw).2 i)
  have hBoundLipData : ∀ i : Fin a, ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.ball (complexify b) (2 * ρ), ∀ w₀ ∈ Metric.ball (complexify b) (2 * ρ),
        ‖(Y₀.bounded i).value w - (Y₀.bounded i).value w₀‖ ≤ L * ‖w - w₀‖ := by
    intro i
    obtain ⟨L, hL, hLip⟩ := analytic_lipschitz_on_ball (complexify b) hρ (hBoundAnalytic i)
    exact ⟨L, hL, fun w hw w₀ hw₀ => hLip w₀ hw₀ w hw⟩
  choose Lbd hLbd using hBoundLipData
  let Ld : ℝ := ∑ i : Fin a,
    Lbd i * ‖stableDirection (C.layout (Pi.single i (1 : ℝ)))‖
  have hLd : 0 ≤ Ld := by
    dsimp [Ld]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hLbd i).1 (norm_nonneg _)
  have hBoundPointLip : ∀ w ∈ Metric.ball (complexify b) (2 * ρ),
      ∀ w₀ ∈ Metric.ball (complexify b) (2 * ρ),
        ‖stableBoundedPointAt Y₀ w - stableBoundedPointAt Y₀ w₀‖ ≤ Ld * ‖w - w₀‖ := by
    intro w hw w₀ hw₀
    let f : Fin a → ℂ := fun i => (Y₀.bounded i).value w
    let g : Fin a → ℂ := fun i => (Y₀.bounded i).value w₀
    have hLayout : stableComplexLayout C f - stableComplexLayout C g =
        ∑ i : Fin a, (f i - g i) • stableDirection (C.layout (Pi.single i (1 : ℝ))) := by
      unfold stableComplexLayout
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [sub_smul]
    have hSecond : (stableComplexLayout C f).2 - (stableComplexLayout C g).2 =
        (stableComplexLayout C f - stableComplexLayout C g).2 := by simp
    have hPointEq : stableBoundedPointAt Y₀ w - stableBoundedPointAt Y₀ w₀ =
        (stableComplexLayout C f - stableComplexLayout C g).2 := by
      unfold stableBoundedPointAt
      rw [← hSecond]
    calc
      ‖stableBoundedPointAt Y₀ w - stableBoundedPointAt Y₀ w₀‖ =
          ‖(stableComplexLayout C f - stableComplexLayout C g).2‖ := by rw [hPointEq]
      _ ≤ ‖stableComplexLayout C f - stableComplexLayout C g‖ := norm_snd_le _
      _ = ‖∑ i : Fin a, (f i - g i) • stableDirection (C.layout (Pi.single i (1 : ℝ)))‖ := by
            rw [hLayout]
      _ ≤ ∑ i : Fin a, ‖(f i - g i) • stableDirection (C.layout (Pi.single i (1 : ℝ)))‖ :=
            norm_sum_le _ _
      _ = ∑ i : Fin a, ‖f i - g i‖ *
          ‖stableDirection (C.layout (Pi.single i (1 : ℝ)))‖ := by
            apply Finset.sum_congr rfl
            intro i _
            rw [norm_smul]
      _ ≤ ∑ i : Fin a, (Lbd i * ‖w - w₀‖) *
          ‖stableDirection (C.layout (Pi.single i (1 : ℝ)))‖ := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_right ((hLbd i).2 w hw w₀ hw₀) (norm_nonneg _)
      _ = Ld * ‖w - w₀‖ := by
            dsimp [Ld]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            ring
  let Sc : ℝ := ∑ i, ∑ l, |F.coefficient i l|
  let Sk : ℝ := ∑ l : Fin m, |clockCoefficients (A.clockExpression 0) l|
  have hSc : 0 ≤ Sc := by
    dsimp [Sc]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSk : 0 ≤ Sk := by
    dsimp [Sk]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Msc : ℝ := 16 * (1 + Sc) * (1 + Lb)
  let Mclock : ℝ := 8 * (Sk + Lc + 1)
  let Mbound : ℝ := 2 * Ld / δ + 1
  have hMsc : 0 ≤ Msc := by positivity
  have hMclock : 0 ≤ Mclock := by positivity
  have hMbound : 0 ≤ Mbound := by positivity
  have hInvρ : 0 ≤ 1 / ρ := by positivity
  let C₀ : ℝ := 1 + 1 / ρ + Msc + Mclock + Mbound
  have hC₀ : 1 ≤ C₀ := by
    change 1 ≤ 1 + 1 / ρ + Msc + Mclock + Mbound
    nlinarith [hInvρ, hMsc, hMclock, hMbound]
  have hCρ : 1 / ρ ≤ C₀ := by
    change 1 / ρ ≤ 1 + 1 / ρ + Msc + Mclock + Mbound
    nlinarith [hInvρ, hMsc, hMclock, hMbound]
  have hCsc : 16 * (1 + Sc) * (1 + Lb) ≤ C₀ := by
    change Msc ≤ 1 + 1 / ρ + Msc + Mclock + Mbound
    nlinarith [hInvρ, hMclock, hMbound]
  have hCclock : 8 * (Sk + Lc + 1) ≤ C₀ := by
    change Mclock ≤ 1 + 1 / ρ + Msc + Mclock + Mbound
    nlinarith [hInvρ, hMsc, hMbound]
  have hCbound : 2 * Ld / δ + 1 ≤ C₀ := by
    change Mbound ≤ 1 + 1 / ρ + Msc + Mclock + Mbound
    nlinarith [hInvρ, hMsc, hMclock]
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  refine ⟨C₀, hC₀, ?_⟩
  intro j hj W hW x₀ x hx₀ hscales hnear
  let c₀ := C₀ * W
  let d₀ := ‖x - x₀‖
  let Q := 4 * (1 + Sc) * W
  let t := 1 + Lb
  let P := 4 * t
  have hC₀W : 1 ≤ c₀ := by dsimp [c₀]; nlinarith [hC₀, hW]
  have hc₀ : 0 < c₀ := lt_of_lt_of_le zero_lt_one hC₀W
  have hρsmall : 1 / C₀ ≤ ρ := by
    have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / ρ) hCρ
    have hinv : 1 / (1 / ρ) = ρ := by field_simp [ne_of_gt hρ]
    rw [hinv] at h
    exact h
  have hdenom : C₀ ≤ c₀ ^ (m + 1) := by
    have hpow : 1 ≤ c₀ ^ m := one_le_pow₀ hC₀W
    have hC₀le : C₀ ≤ c₀ := by dsimp [c₀]; nlinarith [hW, hC₀]
    calc
      C₀ ≤ c₀ := hC₀le
      _ = 1 * c₀ := by ring
      _ ≤ c₀ ^ m * c₀ := mul_le_mul_of_nonneg_right hpow (le_of_lt hc₀)
      _ = c₀ ^ (m + 1) := by rw [pow_succ]
  have hrsmall : 1 / c₀ ^ (m + 1) ≤ 1 / C₀ :=
    one_div_le_one_div_of_le hC₀pos hdenom
  have hOrdNorm :
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
    have hSub : complexOrdinaryPart x - complexOrdinaryPart x₀ =
        complexOrdinaryPart (x - x₀) := by
      funext i
      simp [complexOrdinaryPart]
    calc
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ =
          ‖complexOrdinaryPart (x - x₀)‖ := by rw [hSub]
      _ ≤ ‖x - x₀‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - x₀))).mpr
        intro i
        simpa [complexOrdinaryPart] using
          (norm_le_pi_norm (x - x₀) (Fin.castAdd k i))
  have hOrdDist : dist (complexOrdinaryPart x) (complexify b) < 2 * ρ := by
    have hmove : dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) <
        1 / c₀ ^ (m + 1) := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hOrdNorm hnear
    have h0 : dist (complexOrdinaryPart x₀) (complexify b) < ρ := Metric.mem_ball.mp hx₀
    calc
      dist (complexOrdinaryPart x) (complexify b) ≤
          dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) +
            dist (complexOrdinaryPart x₀) (complexify b) := dist_triangle _ _ _
      _ < 1 / c₀ ^ (m + 1) + ρ := add_lt_add hmove h0
      _ ≤ 2 * ρ := by nlinarith [hrsmall, hρsmall]
  have hOrdX : complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * ρ) :=
    Metric.mem_ball.mpr hOrdDist
  have hOrdX₀ : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (2 * ρ) :=
    Metric.ball_subset_ball (by nlinarith [hρ]) hx₀
  have hOrdDomain : complexOrdinaryPart x ∈ Y₀.ordinaryDomain :=
    hball4 (Metric.ball_subset_ball (by nlinarith [hρ]) hOrdX)
  have hdC₀ : d₀ ≤ 1 / C₀ := by
    dsimp [d₀]
    exact le_trans hnear.le hrsmall
  have hPpos : 0 < P := by dsimp [P, t]; positivity
  have hPone : 1 ≤ P := by dsimp [P, t]; nlinarith [hLb]
  have hQP : Q * P ≤ c₀ := by
    have hc := mul_le_mul_of_nonneg_right hCsc (by positivity : 0 ≤ W)
    calc
      Q * P = 16 * (1 + Sc) * (1 + Lb) * W := by dsimp [Q, P, t]; ring
      _ ≤ C₀ * W := by nlinarith [hc]
      _ = c₀ := by rfl
  have hQPpow : Q ^ m * P ^ m ≤ c₀ ^ m := by
    calc
      Q ^ m * P ^ m = (Q * P) ^ m := (mul_pow Q P m).symm
      _ ≤ c₀ ^ m := by gcongr
  have hm : 1 ≤ m := by
    have hi := (stableLeadNode A).isLt
    omega
  have hPpow : P ≤ P ^ m := by
    have h := pow_le_pow_right₀ hPone hm
    simpa using h
  have htight : t * d₀ * Q ^ m ≤ 1 / (4 * c₀) := by
    have hQcoef : 4 * t * Q ^ m ≤ c₀ ^ m := by
      calc
        4 * t * Q ^ m = P * Q ^ m := rfl
        _ ≤ P ^ m * Q ^ m := mul_le_mul_of_nonneg_right hPpow (pow_nonneg (by positivity) m)
        _ = Q ^ m * P ^ m := by ring
        _ ≤ c₀ ^ m := hQPpow
    have hQcoef' : c₀ * (4 * t * Q ^ m) ≤ c₀ ^ (m + 1) := by
      calc
        c₀ * (4 * t * Q ^ m) ≤ c₀ * c₀ ^ m := mul_le_mul_of_nonneg_left hQcoef hc₀.le
        _ = c₀ ^ (m + 1) := by rw [pow_succ]; ring
    have hdistPow : d₀ * c₀ ^ (m + 1) < 1 := by
      calc
        d₀ * c₀ ^ (m + 1) < (1 / c₀ ^ (m + 1)) * c₀ ^ (m + 1) :=
          mul_lt_mul_of_pos_right hnear (pow_pos hc₀ _)
        _ = 1 := by field_simp [ne_of_gt hc₀]
    have hscaled : 4 * c₀ * (t * d₀ * Q ^ m) < 1 := by
      calc
        4 * c₀ * (t * d₀ * Q ^ m) = d₀ * (c₀ * (4 * t * Q ^ m)) := by ring
        _ ≤ d₀ * c₀ ^ (m + 1) := mul_le_mul_of_nonneg_left hQcoef' (norm_nonneg _)
        _ < 1 := hdistPow
    apply le_of_lt
    apply (lt_div_iff₀ (by positivity : 0 < 4 * c₀)).2
    calc
      t * d₀ * Q ^ m * (4 * c₀) = 4 * c₀ * (t * d₀ * Q ^ m) := by ring
      _ < 1 := hscaled
  have hsmall : t * d₀ * Q ^ m ≤ 1 := by
    have hle : 1 / (4 * c₀) ≤ 1 := by
      have hden : 1 ≤ 4 * c₀ := by
        calc
          1 ≤ 4 := by norm_num
          _ ≤ 4 * c₀ := by
            simpa using mul_le_mul_of_nonneg_left hC₀W (by norm_num : (0 : ℝ) ≤ 4)
      calc
        1 / (4 * c₀) ≤ 1 / 1 := one_div_le_one_div_of_le (by norm_num) hden
        _ = 1 := by norm_num
    exact htight.trans hle
  have hscalePerturb : ∀ l : Fin m, j ≤ l →
      ‖flagScales E₀ x l - flagScales E₀ x₀ l‖ ≤ 1 / (4 * c₀) := by
    have hQone : 1 ≤ Q := by
      dsimp [Q]
      nlinarith [hSc, hW]
    have hd0non : 0 ≤ t * d₀ := mul_nonneg (by dsimp [t]; linarith [hLb]) (norm_nonneg _)
    have hBg : ∀ l : Fin m,
        ‖E₀.background (complexOrdinaryPart x) l -
          E₀.background (complexOrdinaryPart x₀) l‖ ≤ t * d₀ := by
      intro l
      have hLip := hBgLip l (complexOrdinaryPart x) hOrdX
        (complexOrdinaryPart x₀) hOrdX₀
      have hLip' :
          ‖E₀.background (complexOrdinaryPart x) l -
            E₀.background (complexOrdinaryPart x₀) l‖ ≤ Lb * d₀ := by
        exact hLip.trans (mul_le_mul_of_nonneg_left hOrdNorm (hLb))
      dsimp [t, d₀]
      nlinarith [hLip']
    have hFree : ∀ l : Fin k, j ≤ F.freeNode l →
        ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ t * d₀ := by
      intro l hl
      have hcoord : ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ d₀ := by
        dsimp [complexFreePart, d₀]
        exact norm_le_pi_norm (x - x₀) (Fin.natAdd n l)
      have ht : 1 ≤ t := by dsimp [t]; linarith [hLb]
      calc
        ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ d₀ := hcoord
        _ = 1 * d₀ := by ring
        _ ≤ t * d₀ := mul_le_mul_of_nonneg_right ht (norm_nonneg (x - x₀))
    have hZ : ∀ l : Fin m, j ≤ l →
        ‖flagScaleVector F (E₀.background (complexOrdinaryPart x₀))
          (complexFreePart x₀) l‖ ≤ W := by
      intro l hjl
      simpa only [flagScales] using hscales l hjl
    have hpert := flagScaleVector_perturb_local F j hW hd0non hZ hBg hFree hsmall
    intro l hjl
    have hmain := hpert l hjl
    have hexp : m - l.val ≤ m := by omega
    have hpow : Q ^ (m - l.val) ≤ Q ^ m := pow_le_pow_right₀ hQone hexp
    have hbound := hmain.trans (mul_le_mul_of_nonneg_left hpow hd0non)
    change ‖flagScaleVector F (E₀.background (complexOrdinaryPart x)) (complexFreePart x) l -
      flagScaleVector F (E₀.background (complexOrdinaryPart x₀)) (complexFreePart x₀) l‖ ≤
        1 / (4 * c₀)
    exact hbound.trans htight
  have hcoeffPrimary :
      clockCoefficients (A.clockExpression 0) = (stablePrimary A).coefficient := by
    have h := (stable_clock_primary A).choose_spec
    conv_lhs => rw [h]
    rfl
  have hcoeffZero : ∀ l : Fin m, l.val < j.val →
      clockCoefficients (A.clockExpression 0) l = 0 := by
    intro l hlj
    rw [hcoeffPrimary]
    have hlead : l < stableLeadNode A :=
      Fin.lt_iff_val_lt_val.mpr (lt_of_lt_of_le hlj (Fin.le_iff_val_le_val.mp hj))
    exact (stablePrimary A).positive_leading.choose_spec.2 l hlead
  have hClockIdentity :
      (Y₀.point x).1 - (Y₀.point x₀).1 =
        (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
          (flagScales E₀ x l - flagScales E₀ x₀ l)) +
          (Y₀.clock.value (complexOrdinaryPart x) - Y₀.clock.value (complexOrdinaryPart x₀)) := by
    dsimp [StableChartData.point, flagComplexClock]
    calc
      (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E₀ x l +
          Y₀.clock.value (complexOrdinaryPart x)) -
        (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E₀ x₀ l +
          Y₀.clock.value (complexOrdinaryPart x₀)) =
        ((∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E₀ x l) -
          (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E₀ x₀ l)) +
          (Y₀.clock.value (complexOrdinaryPart x) - Y₀.clock.value (complexOrdinaryPart x₀)) := by abel
      _ = _ := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        ring
  have hClockSum :
      ‖∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
          (flagScales E₀ x l - flagScales E₀ x₀ l)‖ ≤ Sk * (1 / (4 * c₀)) := by
    calc
      _ ≤ ∑ l : Fin m, ‖(clockCoefficients (A.clockExpression 0) l : ℂ) *
          (flagScales E₀ x l - flagScales E₀ x₀ l)‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |clockCoefficients (A.clockExpression 0) l| *
          (1 / (4 * c₀)) := by
        apply Finset.sum_le_sum
        intro l _
        by_cases hl : l.val < j.val
        · simp [hcoeffZero l hl]
        · have hjl : j ≤ l := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hl)
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (hscalePerturb l hjl) (abs_nonneg _)
      _ = Sk * (1 / (4 * c₀)) := by
        dsimp [Sk]
        rw [Finset.sum_mul]
  have hclockdiff :
      ‖Y₀.clock.value (complexOrdinaryPart x) -
        Y₀.clock.value (complexOrdinaryPart x₀)‖ ≤ Lc * d₀ := by
    have hOrdNorm' : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ d₀ := by
      simpa [d₀] using hOrdNorm
    exact (hClockLip (complexOrdinaryPart x₀) hOrdX₀ (complexOrdinaryPart x) hOrdX).trans
      (mul_le_mul_of_nonneg_left hOrdNorm' hLc)
  have hclockBound : ‖(Y₀.point x).1 - (Y₀.point x₀).1‖ < 1 / 2 := by
    have hscaleCoeff : Sk * (1 / (4 * c₀)) ≤ Sk / (4 * C₀) := by
      apply mul_le_mul_of_nonneg_left ?_ hSk
      have hden : 4 * C₀ ≤ 4 * c₀ := by dsimp [c₀]; nlinarith [hC₀, hW]
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hden
    have hclockPart : Lc * d₀ ≤ Lc / C₀ :=
      mul_le_mul_of_nonneg_left (by simpa only [one_div] using hdC₀) hLc
    have hnum : 8 * (Sk / 4 + Lc) ≤ C₀ := by
      calc
        8 * (Sk / 4 + Lc) ≤ 8 * (Sk + Lc + 1) := by nlinarith [hSk]
        _ ≤ C₀ := hCclock
    have hratio : (Sk / 4 + Lc) / C₀ ≤ 1 / 8 :=
      (div_le_iff₀ hC₀pos).2 (by nlinarith [hnum])
    have hcombine : Sk / (4 * C₀) + Lc / C₀ = (Sk / 4 + Lc) / C₀ := by
      field_simp [ne_of_gt hC₀pos]
    calc
      ‖(Y₀.point x).1 - (Y₀.point x₀).1‖ ≤
          Sk * (1 / (4 * c₀)) + Lc * d₀ := by
            rw [hClockIdentity]
            exact (norm_add_le _ _).trans (add_le_add hClockSum hclockdiff)
      _ ≤ Sk / (4 * C₀) + Lc / C₀ := add_le_add hscaleCoeff hclockPart
      _ = (Sk / 4 + Lc) / C₀ := hcombine
      _ ≤ 1 / 8 := hratio
      _ < 1 / 2 := by norm_num
  have hLdStrict : Ld / C₀ < δ := by
    have hCstep : 2 * Ld / δ ≤ C₀ := by linarith
    have hprod : 2 * Ld ≤ C₀ * δ := (div_le_iff₀ hδ).mp hCstep
    apply (div_lt_iff₀ hC₀pos).2
    nlinarith [hLd, mul_pos hC₀pos hδ]
  have hboundedBound :
      ‖(Y₀.point x).2 - (Y₀.point x₀).2‖ < δ := by
    have hLip := hBoundPointLip (complexOrdinaryPart x) hOrdX
      (complexOrdinaryPart x₀) hOrdX₀
    have hLip' :
        ‖stableBoundedPointAt Y₀ (complexOrdinaryPart x) -
          stableBoundedPointAt Y₀ (complexOrdinaryPart x₀)‖ ≤ Ld * d₀ :=
      hLip.trans (mul_le_mul_of_nonneg_left hOrdNorm hLd)
    calc
      ‖(Y₀.point x).2 - (Y₀.point x₀).2‖ =
          ‖stableBoundedPointAt Y₀ (complexOrdinaryPart x) -
            stableBoundedPointAt Y₀ (complexOrdinaryPart x₀)‖ := rfl
      _ ≤ Ld * d₀ := hLip'
      _ ≤ Ld / C₀ := mul_le_mul_of_nonneg_left (by simpa only [one_div] using hdC₀) hLd
      _ < δ := hLdStrict
  exact ⟨hOrdDomain, hclockBound, hboundedBound⟩

end Hilbert16.OneRateLayers
