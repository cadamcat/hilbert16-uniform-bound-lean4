import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ThetaMotionPoly
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExponentPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableFactorAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Polynomial motion of the clock correction

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

private lemma flagShiftFrom_mul_exp_motion (j : ℕ) (ν : Space m)
    (x₀ x : ComplexSpace (n + k)) (ε : ℝ) (hε : 0 ≤ ε)
    (hscales : ∀ l : Fin m, j ≤ l.val →
      ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε) :
    ∃ δ : ℂ, ‖δ‖ ≤ (∑ l, |ν l|) * ε ∧
      flagShiftFrom E j ν x = flagShiftFrom E j ν x₀ * Complex.exp δ := by
  let δ : ℂ := -∑ l : Fin m, if j ≤ l.val then
    (ν l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0
  refine ⟨δ, ?_, ?_⟩
  · dsimp [δ]
    rw [norm_neg]
    calc
      ‖∑ l : Fin m, if j ≤ l.val then
          (ν l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0‖
          ≤ ∑ l : Fin m, ‖if j ≤ l.val then
            (ν l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |ν l| * ε := by
        apply Finset.sum_le_sum
        intro l hl
        by_cases hj : j ≤ l.val
        · simpa [hj, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
            (mul_le_mul_of_nonneg_left (hscales l hj) (abs_nonneg (ν l)))
        · simp [hj]
          exact mul_nonneg (abs_nonneg (ν l)) hε
      _ = (∑ l : Fin m, |ν l|) * ε := by rw [Finset.sum_mul]
  · have hsum :
        (∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) =
          (∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x₀ l else 0) +
            (∑ l : Fin m, if j ≤ l.val then
              (ν l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      by_cases hj : j ≤ l.val
      · simp only [hj, ↓reduceIte]
        ring
      · simp [hj]
    have hneg :
        -(∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) =
          -(∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x₀ l else 0) + δ := by
      rw [hsum]
      dsimp [δ]
      ring
    unfold flagShiftFrom
    rw [hneg, Complex.exp_add]

private lemma exp_eq_mul_exp_sub (u v : ℂ) :
    Complex.exp u = Complex.exp v * Complex.exp (u - v) := by
  calc
    Complex.exp u = Complex.exp (v + (u - v)) := by congr 1 <;> ring
    _ = Complex.exp v * Complex.exp (u - v) := Complex.exp_add _ _

private lemma flagFirstIndex_zero_of_lt_local {ν : Space m} {l : ℕ} (hl : l < m)
    (hlt : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  rw [hfind] at hlt
  exact Nat.find_min hex hlt ⟨hl, hne⟩

private lemma flagShiftFrom_zero_eq_from_of_firstIndex {E : FlagChartExtension D}
    (j : ℕ) (ν : Space m) (x : ComplexSpace (n + k))
    (hj : j ≤ flagFirstIndex ν) : flagShiftFrom E 0 ν x = flagShiftFrom E j ν x := by
  have hsum :
      (∑ l : Fin m, if 0 ≤ l.val then
        (ν l : ℂ) * flagScales E x l else 0) =
        ∑ l : Fin m, if j ≤ l.val then
          (ν l : ℂ) * flagScales E x l else 0 := by
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hjl : j ≤ l.val
    · simp [hjl]
    · have hlt : l.val < flagFirstIndex ν :=
        (Nat.lt_of_not_ge hjl).trans_le hj
      have hz := flagFirstIndex_zero_of_lt_local l.isLt hlt
      simp [hjl, hz]
  unfold flagShiftFrom
  rw [hsum]

private def stablePointAtMotion {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (j : ℕ) (x : ComplexSpace (n + k)) :
    (Fin (m + 3) → ℂ) × ComplexSpace n := by
  classical
  exact ((fun t => by
      letI : Decidable (flagFirstIndex (stableExponent A t) < j) :=
        Classical.propDecidable _
      exact if flagFirstIndex (stableExponent A t) < j then 0 else
        flagShiftFrom E 0 (stableExponent A t) x * stableFactor Y t (complexOrdinaryPart x)),
    complexOrdinaryPart x)

private lemma stableFactor_mul_exp_motion {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (t : Fin (m + 3)) (x₀ x : ComplexSpace (n + k)) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hbackground : ∀ l : Fin m,
      ‖E.background (complexOrdinaryPart x) l - E.background (complexOrdinaryPart x₀) l‖ ≤ ε)
    (hclock : ‖Y.clock.value (complexOrdinaryPart x) -
        Y.clock.value (complexOrdinaryPart x₀)‖ ≤ ε) :
    ∃ δ : ℂ, ‖δ‖ ≤ 3 * ε ∧
      stableFactor Y t (complexOrdinaryPart x) =
        stableFactor Y t (complexOrdinaryPart x₀) * Complex.exp δ := by
  classical
  let w := complexOrdinaryPart x
  let w₀ := complexOrdinaryPart x₀
  let o := Y.clock.value w
  let o₀ := Y.clock.value w₀
  have hclock' : ‖o - o₀‖ ≤ ε := hclock
  have hbackground' (l : Fin m) : ‖E.background w l - E.background w₀ l‖ ≤ ε :=
    hbackground l
  by_cases ht0 : t.val = 0
  · refine ⟨(-o) - (-o₀), ?_, ?_⟩
    · calc
        ‖(-o) - (-o₀)‖ = ‖-(o - o₀)‖ := by congr 1 <;> ring
        _ = ‖o - o₀‖ := norm_neg _
        _ ≤ ε := hclock'
        _ ≤ 3 * ε := by nlinarith [hε]
    · have hrel := exp_eq_mul_exp_sub (-o) (-o₀)
      simpa [stableFactor, w, w₀, o, o₀, ht0] using hrel
  · by_cases ht1 : t.val = 1
    · let i := stableLeadNode A
      let u := E.background w i - o
      let u₀ := E.background w₀ i - o₀
      have hdelta : ‖u - u₀‖ ≤ 2 * ε := by
        have heq : u - u₀ = (E.background w i - E.background w₀ i) - (o - o₀) := by
          dsimp [u, u₀]
          ring
        rw [heq]
        calc
          ‖(E.background w i - E.background w₀ i) - (o - o₀)‖ ≤
              ‖E.background w i - E.background w₀ i‖ + ‖o - o₀‖ := norm_sub_le _ _
          _ ≤ ε + ε := add_le_add (hbackground' i) hclock'
          _ = 2 * ε := by ring
      refine ⟨u - u₀, hdelta.trans (by nlinarith [hε]), ?_⟩
      have hrel := exp_eq_mul_exp_sub u u₀
      simpa [stableFactor, w, w₀, o, o₀, ht0, ht1, u, u₀, i] using hrel
    · by_cases ht2 : t.val = 2
      · let i := stableLeadNode A
        let u := -E.background w i
        let u₀ := -E.background w₀ i
        have hdelta : ‖u - u₀‖ ≤ ε := by
          have heq : u - u₀ = -(E.background w i - E.background w₀ i) := by
            dsimp [u, u₀]
            ring
          rw [heq, norm_neg]
          exact hbackground' i
        refine ⟨u - u₀, hdelta.trans (by nlinarith [hε]), ?_⟩
        have hrel := exp_eq_mul_exp_sub u u₀
        have hfactor :
            Complex.exp u / (stableLeadCoeff A : ℂ) =
              (Complex.exp u₀ / (stableLeadCoeff A : ℂ)) * Complex.exp (u - u₀) := by
          rw [hrel]
          ring
        simpa [stableFactor, w, w₀, ht0, ht1, ht2, u, u₀, i] using hfactor
      · by_cases ht3 : 3 ≤ t.val
        · let l := stableRatioNode t ht3
          by_cases hu : StableRatioUsed A l
          · let i := stableLeadNode A
            let u := E.background w l - E.background w i
            let u₀ := E.background w₀ l - E.background w₀ i
            have hdelta : ‖u - u₀‖ ≤ 2 * ε := by
              have heq : u - u₀ = (E.background w l - E.background w₀ l) -
                  (E.background w i - E.background w₀ i) := by
                dsimp [u, u₀]
                ring
              rw [heq]
              calc
                ‖(E.background w l - E.background w₀ l) -
                    (E.background w i - E.background w₀ i)‖ ≤
                    ‖E.background w l - E.background w₀ l‖ +
                      ‖E.background w i - E.background w₀ i‖ := norm_sub_le _ _
                _ ≤ ε + ε := add_le_add (hbackground' l) (hbackground' i)
                _ = 2 * ε := by ring
            refine ⟨u - u₀, hdelta.trans (by nlinarith [hε]), ?_⟩
            have hrel := exp_eq_mul_exp_sub u u₀
            simpa [stableFactor, w, w₀, ht0, ht1, ht2, ht3, l, hu, u, u₀, i] using hrel
          · refine ⟨(-o) - (-o₀), ?_, ?_⟩
            · calc
                ‖(-o) - (-o₀)‖ = ‖-(o - o₀)‖ := by congr 1 <;> ring
                _ = ‖o - o₀‖ := norm_neg _
                _ ≤ ε := hclock'
                _ ≤ 3 * ε := by nlinarith [hε]
            · have hrel := exp_eq_mul_exp_sub (-o) (-o₀)
              simpa [stableFactor, w, w₀, o, o₀, ht0, ht1, ht2, ht3, l, hu] using hrel
        · omega

private lemma stablePointAt_coordinate_motion {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (j : ℕ) (x₀ x : ComplexSpace (n + k))
    (ε W N₀ κ₁ : ℝ) (hε : 0 ≤ ε) (hW : 0 ≤ W)
    (hsmall : ε * κ₁ ≤ 1) (hN : ∀ t : Fin (m + 3),
      (∑ l : Fin m, |stableExponent A t l|) ≤ N₀)
    (hDκ : N₀ + 3 ≤ κ₁)
    (hcenter : ∀ (t : Fin (m + 3)),
      ¬ flagFirstIndex (stableExponent A t) < j →
      ‖(stablePointAtMotion Y j x₀).1 t‖ ≤ W)
    (hscales : ∀ l : Fin m, j ≤ l.val →
      ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε)
    (hbackground : ∀ l : Fin m,
      ‖E.background (complexOrdinaryPart x) l -
        E.background (complexOrdinaryPart x₀) l‖ ≤ ε)
    (hclock : ‖Y.clock.value (complexOrdinaryPart x) -
        Y.clock.value (complexOrdinaryPart x₀)‖ ≤ ε) :
    ∀ (t : Fin (m + 3)),
      ‖(stablePointAtMotion Y j x).1 t - (stablePointAtMotion Y j x₀).1 t‖ ≤
        2 * W * (N₀ + 3) * ε := by
  have hN₀ : 0 ≤ N₀ := by
    have hsum : 0 ≤ ∑ l : Fin m, |stableExponent A (⟨0, by omega⟩ : Fin (m + 3)) l| :=
      Finset.sum_nonneg fun l _ => abs_nonneg _
    exact hsum.trans (hN ⟨0, by omega⟩)
  intro t
  by_cases ht : flagFirstIndex (stableExponent A t) < j
  · simp [stablePointAtMotion, ht]
    positivity
  · have hj : j ≤ flagFirstIndex (stableExponent A t) := Nat.le_of_not_gt ht
    obtain ⟨δs, hδs, hshift⟩ :=
      flagShiftFrom_mul_exp_motion j (stableExponent A t) x₀ x ε hε hscales
    obtain ⟨δf, hδf, hfactor⟩ := stableFactor_mul_exp_motion Y t x₀ x ε hε hbackground hclock
    let δ := δs + δf
    have hsumExp : ‖δ‖ ≤ (N₀ + 3) * ε := by
      have hS := hN t
      calc
        ‖δ‖ ≤ ‖δs‖ + ‖δf‖ := norm_add_le _ _
        _ ≤ (∑ l : Fin m, |stableExponent A t l|) * ε + 3 * ε :=
          add_le_add hδs hδf
        _ = ((∑ l : Fin m, |stableExponent A t l|) + 3) * ε := by ring
        _ ≤ (N₀ + 3) * ε :=
          mul_le_mul_of_nonneg_right (by linarith) hε
    have hsmall' : ‖δ‖ ≤ 1 := by
      calc
        ‖δ‖ ≤ (N₀ + 3) * ε := hsumExp
        _ ≤ κ₁ * ε := mul_le_mul_of_nonneg_right hDκ hε
        _ = ε * κ₁ := by ring
        _ ≤ 1 := hsmall
    have hpx : (stablePointAtMotion Y j x).1 t =
        flagShiftFrom E j (stableExponent A t) x *
          stableFactor Y t (complexOrdinaryPart x) := by
      simp only [stablePointAtMotion, if_neg ht]
      rw [flagShiftFrom_zero_eq_from_of_firstIndex j (stableExponent A t) x hj]
    have hpx₀ : (stablePointAtMotion Y j x₀).1 t =
        flagShiftFrom E j (stableExponent A t) x₀ *
          stableFactor Y t (complexOrdinaryPart x₀) := by
      simp only [stablePointAtMotion, if_neg ht]
      rw [flagShiftFrom_zero_eq_from_of_firstIndex j (stableExponent A t) x₀ hj]
    have hrel : (stablePointAtMotion Y j x).1 t =
        (stablePointAtMotion Y j x₀).1 t * Complex.exp δ := by
      rw [hpx, hpx₀, hshift, hfactor]
      dsimp [δ]
      rw [Complex.exp_add]
      ring
    have hdiff : (stablePointAtMotion Y j x).1 t -
        (stablePointAtMotion Y j x₀).1 t =
        (stablePointAtMotion Y j x₀).1 t * (Complex.exp δ - 1) := by rw [hrel]; ring
    rw [hdiff, norm_mul]
    have hexp := Complex.norm_exp_sub_one_le hsmall'
    have hcenter' := hcenter t ht
    calc
      ‖(stablePointAtMotion Y j x₀).1 t‖ * ‖Complex.exp δ - 1‖ ≤
          W * (2 * ‖δ‖) := by
            exact mul_le_mul hcenter' hexp (by positivity) (by positivity)
      _ ≤ W * (2 * ((N₀ + 3) * ε)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsumExp (by norm_num)) hW
      _ = 2 * W * (N₀ + 3) * ε := by ring

/- Proof sketch. (The clock term of `Θ` in `stableTheta` is `o · y₂`, 07-regular.tex:436–445.) `Θ(y) = ∑_l (c_l/A₀) y_{3+l} + (o/A₀) y₂` (`stableTheta`). At the evaluation point of band `j` the early
slots are zero and every late slot `t` is the actual argument `exp (-∑_l ν_{t,l} Z_l) · factor_t(ord)` with
`ν_t` vanishing before `j` (`FlagPresentation.argument_eq_shifted`: its first index is `≥ j`), so it depends only on the
scales from node `j` on and the ordinary part: `arg_t x = arg_t x₀ · exp w_t`, `‖w_t‖ ≤ (∑_l |ν_{t,l}|) ε + ‖Δ log factor_t‖`;
the factors are `exp` of linear combinations of backgrounds and the clock remainder (`stableFactor`: `e^{-o}`,
`e^{B_i - o}`, `e^{-B_i}/A₀`, `e^{B_l - B_i}`), so `‖Δ log factor_t‖ ≤ 3 ε`. Hence `‖Δ arg_t‖ ≤ 2 Cν ε ‖arg_t x₀‖ ≤
2 Cν ε W` for `Cν ε ≤ 1`, `Cν := 3 + max_t ∑_l |ν_{t,l}|`. The coefficient `o / A₀` of `y₂` moves by `ε / A₀` with
`‖o‖ ≤ K₀ + 1`, `‖y₂‖ ≤ W`. Sum: `‖ΔΘ‖ ≤ κ₁ ε (1 + W)` with `κ₁ := (∑_l |c_l / A₀| + (K₀ + 2)/A₀) · 2 Cν + 1/A₀`. -/
/-- Before the first index of the inverse leading clock, the clock correction `Θ` at the evaluation point of band
`j` moves by at most `κ₁ ε (1 + W)` on points where the scales from node `j` on, the backgrounds and the clock
remainder move by `ε ≤ 1/κ₁`, the late small arguments at the centre being bounded by `W`.
Source: `07-regular.tex:436–447,528–557`. -/
theorem stableTheta_pointAt_motion_poly (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (j : ℕ)
    (K₀ : ℝ) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ (W ε : ℝ) (x₀ x : ComplexSpace (n + k)), 0 ≤ ε → 0 ≤ W → ε * κ₁ ≤ 1 →
      (∀ t, ¬ (stablePresentation X C word Y 0 0).Early j t →
        ‖((stablePresentation X C word Y 0 0).pointAt j x₀).1 t‖ ≤ W) →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε) →
      (∀ l, ‖E.background (complexOrdinaryPart x) l - E.background (complexOrdinaryPart x₀) l‖ ≤ ε) →
      ‖Y.clock.value (complexOrdinaryPart x₀)‖ ≤ K₀ →
      ‖Y.clock.value (complexOrdinaryPart x) - Y.clock.value (complexOrdinaryPart x₀)‖ ≤ ε →
      ‖stableTheta Y ((stablePresentation X C word Y 0 0).pointAt j x) -
        stableTheta Y ((stablePresentation X C word Y 0 0).pointAt j x₀)‖ ≤ κ₁ * ε * (1 + W) := by
  classical
  let N₀ : ℝ := ∑ t : Fin (m + 3), ∑ l : Fin m, |stableExponent A t l|
  let R₀ : ℝ := ∑ l : Fin m, |stableRatioCoeff A l|
  let D₀ : ℝ := N₀ + 3
  let L₀ : ℝ := 2 * R₀ * D₀ + (3 + 2 * |K₀| * D₀)
  let κ₁ : ℝ := D₀ + L₀ + 1
  have hN₀ : 0 ≤ N₀ := by
    dsimp [N₀]
    positivity
  have hR₀ : 0 ≤ R₀ := by
    dsimp [R₀]
    positivity
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; linarith
  have hL₀ : 0 ≤ L₀ := by
    dsimp [L₀]
    positivity
  have hκ₁ : 0 < κ₁ := by dsimp [κ₁]; linarith
  have hN (t : Fin (m + 3)) :
      (∑ l : Fin m, |stableExponent A t l|) ≤ N₀ := by
    dsimp [N₀]
    exact Finset.single_le_sum
      (f := fun t : Fin (m + 3) => ∑ l : Fin m, |stableExponent A t l|)
      (fun t _ => Finset.sum_nonneg fun l _ => abs_nonneg _)
      (Finset.mem_univ t)
  have hDκ : N₀ + 3 ≤ κ₁ := by dsimp [D₀, κ₁]; linarith [hL₀]
  have hLκ : L₀ ≤ κ₁ := by dsimp [κ₁]; linarith [hD₀]
  refine ⟨κ₁, hκ₁, ?_⟩
  intro W ε x₀ x hε hW hsmall hcenter hscales hbackground hclock₀ hclock
  have hpoint : (stablePresentation X C word Y 0 0).pointAt j x =
      stablePointAtMotion Y j x := by
    apply Prod.ext
    · funext t
      by_cases ht : flagFirstIndex (stableExponent A t) < j
      · simp [stablePresentation, FlagPresentation.pointAt, FlagPresentation.Early,
          FlagPresentation.argument, stablePointAtMotion, ht]
      · simp [stablePresentation, FlagPresentation.pointAt, FlagPresentation.Early,
          FlagPresentation.argument, stablePointAtMotion, ht]
    · rfl
  have hpoint₀ : (stablePresentation X C word Y 0 0).pointAt j x₀ =
      stablePointAtMotion Y j x₀ := by
    apply Prod.ext
    · funext t
      by_cases ht : flagFirstIndex (stableExponent A t) < j
      · simp [stablePresentation, FlagPresentation.pointAt, FlagPresentation.Early,
          FlagPresentation.argument, stablePointAtMotion, ht]
      · simp [stablePresentation, FlagPresentation.pointAt, FlagPresentation.Early,
          FlagPresentation.argument, stablePointAtMotion, ht]
    · rfl
  rw [hpoint, hpoint₀]
  have hsmallD : D₀ * ε ≤ 1 := by
    calc
      D₀ * ε = ε * D₀ := by ring
      _ ≤ ε * κ₁ := mul_le_mul_of_nonneg_left hDκ hε
      _ ≤ 1 := hsmall
  have hcenter' : ∀ (t : Fin (m + 3)),
      ¬ flagFirstIndex (stableExponent A t) < j →
      ‖(stablePointAtMotion Y j x₀).1 t‖ ≤ W := by
    intro t ht
    have htP : ¬ (stablePresentation X C word Y 0 0).Early j t := by
      simpa [stablePresentation, FlagPresentation.Early] using ht
    by_cases hearly : flagFirstIndex (stableExponent A t) < j
    · exact False.elim (ht hearly)
    · have h := hcenter t htP
      rw [hpoint₀] at h
      exact h
  have hcoord := stablePointAt_coordinate_motion Y j x₀ x ε W N₀ κ₁
    hε hW hsmall hN hDκ hcenter' hscales hbackground hclock
  let y := stablePointAtMotion Y j x
  let y₀ := stablePointAtMotion Y j x₀
  let t₂ : Fin (m + 3) := ⟨2, by omega⟩
  let o := Y.clock.value (complexOrdinaryPart x)
  let o₀ := Y.clock.value (complexOrdinaryPart x₀)
  have hclockNorm : ‖o - o₀‖ ≤ ε := by simpa [o, o₀] using hclock
  have hy₀ : ‖y₀.1 t₂‖ ≤ W := by
    by_cases h2 : flagFirstIndex (stableExponent A t₂) < j
    · simp [y₀, stablePointAtMotion, h2, hW]
    · exact hcenter' t₂ h2
  have hy : ‖y.1 t₂‖ ≤ 3 * W := by
    calc
      ‖y.1 t₂‖ ≤
          ‖y.1 t₂ - y₀.1 t₂‖ +
            ‖y₀.1 t₂‖ := by
              calc
                _ = ‖(y.1 t₂ - y₀.1 t₂) + y₀.1 t₂‖ := by congr 1 <;> ring
                _ ≤ _ := norm_add_le _ _
      _ ≤ 2 * W * D₀ * ε + W := add_le_add (hcoord t₂) hy₀
      _ ≤ 3 * W := by
        have hprod : W * (D₀ * ε) ≤ W := by
          calc
            W * (D₀ * ε) ≤ W * 1 := mul_le_mul_of_nonneg_left hsmallD hW
            _ = W := by ring
        calc
          2 * W * D₀ * ε + W = 2 * (W * (D₀ * ε)) + W := by ring
          _ ≤ 2 * W + W := add_le_add (mul_le_mul_of_nonneg_left hprod (by norm_num)) le_rfl
          _ = 3 * W := by ring
  have hyDiff : ‖y.1 t₂ - y₀.1 t₂‖ ≤ 2 * W * D₀ * ε := by
    simpa [y, y₀, D₀] using hcoord t₂
  have hclockprod : ‖o * y.1 t₂ - o₀ * y₀.1 t₂‖ ≤
      3 * W * ε + |K₀| * (2 * W * D₀ * ε) := by
    have hfactor : o * y.1 t₂ - o₀ * y₀.1 t₂ =
        (o - o₀) * y.1 t₂ + o₀ * (y.1 t₂ - y₀.1 t₂) := by ring
    rw [hfactor]
    have ho₀ : ‖o₀‖ ≤ |K₀| := by
      dsimp [o₀]
      exact (hclock₀.trans (le_abs_self K₀))
    calc
      ‖(o - o₀) * y.1 t₂ + o₀ * (y.1 t₂ - y₀.1 t₂)‖ ≤
          ‖o - o₀‖ * ‖y.1 t₂‖ + ‖o₀‖ * ‖y.1 t₂ - y₀.1 t₂‖ := by
              calc
                _ ≤ ‖(o - o₀) * y.1 t₂‖ + ‖o₀ * (y.1 t₂ - y₀.1 t₂)‖ := norm_add_le _ _
                _ = _ := by rw [norm_mul, norm_mul]
      _ ≤ ε * (3 * W) + |K₀| * (2 * W * D₀ * ε) := by
        apply add_le_add
        · exact mul_le_mul hclockNorm hy (norm_nonneg _) (by positivity)
        · calc
            ‖o₀‖ * ‖y.1 t₂ - y₀.1 t₂‖ ≤
                |K₀| * ‖y.1 t₂ - y₀.1 t₂‖ :=
              mul_le_mul_of_nonneg_right ho₀ (norm_nonneg _)
            _ ≤ |K₀| * (2 * W * D₀ * ε) :=
              mul_le_mul_of_nonneg_left hyDiff (abs_nonneg K₀)
      _ = 3 * W * ε + |K₀| * (2 * W * D₀ * ε) := by ring
  have hratio :
      ‖∑ l : Fin m, (stableRatioCoeff A l : ℂ) *
          (y.1 (stableRatioIndex l) - y₀.1 (stableRatioIndex l))‖ ≤
        R₀ * (2 * W * D₀ * ε) := by
    calc
      ‖∑ l : Fin m, (stableRatioCoeff A l : ℂ) *
          (y.1 (stableRatioIndex l) - y₀.1 (stableRatioIndex l))‖ ≤
          ∑ l : Fin m, ‖(stableRatioCoeff A l : ℂ) *
            (y.1 (stableRatioIndex l) - y₀.1 (stableRatioIndex l))‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |stableRatioCoeff A l| * (2 * W * D₀ * ε) := by
        apply Finset.sum_le_sum
        intro l hl
        simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
          (mul_le_mul_of_nonneg_left (hcoord (stableRatioIndex l))
            (abs_nonneg (stableRatioCoeff A l)))
      _ = R₀ * (2 * W * D₀ * ε) := by
        dsimp [R₀]
        rw [Finset.sum_mul]
  have hratioEq :
      (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) -
        (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y₀.1 (stableRatioIndex l)) =
      ∑ l : Fin m, (stableRatioCoeff A l : ℂ) *
        (y.1 (stableRatioIndex l) - y₀.1 (stableRatioIndex l)) := by
    calc
      _ = ∑ l : Fin m,
          ((stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l) -
            (stableRatioCoeff A l : ℂ) * y₀.1 (stableRatioIndex l)) := by
              rw [← Finset.sum_sub_distrib]
      _ = ∑ l : Fin m,
          (stableRatioCoeff A l : ℂ) *
            (y.1 (stableRatioIndex l) - y₀.1 (stableRatioIndex l)) := by
              apply Finset.sum_congr rfl
              intro l hl
              ring
  have hthetaEq : stableTheta Y y - stableTheta Y y₀ =
      (∑ l : Fin m, (stableRatioCoeff A l : ℂ) *
        (y.1 (stableRatioIndex l) - y₀.1 (stableRatioIndex l))) +
        (o * y.1 t₂ - o₀ * y₀.1 t₂) := by
    unfold stableTheta
    calc
      ((∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) +
          o * y.1 t₂) -
        ((∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y₀.1 (stableRatioIndex l)) +
          o₀ * y₀.1 t₂) =
        ((∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) -
          (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y₀.1 (stableRatioIndex l))) +
          (o * y.1 t₂ - o₀ * y₀.1 t₂) := by abel
      _ = _ := by rw [hratioEq]
  have hthetaBound : ‖stableTheta Y y - stableTheta Y y₀‖ ≤
      R₀ * (2 * W * D₀ * ε) +
        (3 * W * ε + |K₀| * (2 * W * D₀ * ε)) := by
    calc
      ‖stableTheta Y y - stableTheta Y y₀‖ =
          ‖(∑ l : Fin m, (stableRatioCoeff A l : ℂ) *
              (y.1 (stableRatioIndex l) - y₀.1 (stableRatioIndex l))) +
            (o * y.1 t₂ - o₀ * y₀.1 t₂)‖ := by rw [hthetaEq]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hratio hclockprod)
  have hbound :
      R₀ * (2 * W * D₀ * ε) +
        (3 * W * ε + |K₀| * (2 * W * D₀ * ε)) ≤
        L₀ * (ε * W) := by
    apply le_of_eq
    dsimp [L₀]
    ring
  have hLmul : L₀ * (ε * W) ≤ κ₁ * (ε * W) :=
    mul_le_mul_of_nonneg_right hLκ (mul_nonneg hε hW)
  have hWle : W ≤ 1 + W := by linarith
  have hκε : 0 ≤ κ₁ * ε := mul_nonneg (le_of_lt hκ₁) hε
  calc
    ‖stableTheta Y y - stableTheta Y y₀‖ ≤
        R₀ * (2 * W * D₀ * ε) +
          (3 * W * ε + |K₀| * (2 * W * D₀ * ε)) := hthetaBound
    _ ≤ L₀ * (ε * W) := hbound
    _ ≤ κ₁ * (ε * W) := hLmul
    _ ≤ κ₁ * ε * (1 + W) := by
      calc
        κ₁ * (ε * W) = κ₁ * ε * W := by ring
        _ ≤ κ₁ * ε * (1 + W) := by
          exact mul_le_mul_of_nonneg_left hWle hκε

end Hilbert16.OneRateLayers
