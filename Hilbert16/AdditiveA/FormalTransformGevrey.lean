import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.FormalSlopeGevrey
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.DerivCauchy
import Hilbert16.AdditiveA.Pending.EulerCauchy
import Hilbert16.AdditiveA.Pending.FiberInvBound
import Hilbert16.AdditiveA.Pending.FiberMajorantBound
import Hilbert16.AdditiveA.Pending.ForcingCenter
import Hilbert16.AdditiveA.Pending.FormalTransformAnalytic
import Hilbert16.AdditiveA.Pending.PolyMajorant
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Gevrey bounds of the formal fiber change

For a fixed order `N` the coefficients `T̂_k`, `k ≤ N`, are estimated on
polydiscs shrinking both in the profiles and in the fiber coordinate: each
step loses `1 / (4 N)` of the profile room in the Euler operator and
`1 / (2 N)` of the fiber disk in `u ∂_u`, while the inverse of `u ∂_u - 1`
loses nothing. The slope coefficients are Gevrey, so their convolution with
the earlier fiber coefficients is a geometric sum after scaling by
`(C N) ^ k`, and the forcing is majorized around the fiber coordinate by the
Cauchy majorant of the field. At `k = N` this gives `C ^ (N+1) N!` on a
quarter of the profile room and half the fiber disk.
Source: `06-additive.tex:475–560`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric Polynomial
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

set_option maxHeartbeats 8000000 in
/-- Scaled bounds of the formal fiber change for a fixed order `N` on
shrinking rooms. Source: `06-additive.tex:475–560`. -/
theorem formal_transform_scaled (S : AdditiveASpec) {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) :
    ∃ (Cf ε θ : ℝ), 1 ≤ Cf ∧ 0 ≤ ε ∧ 0 ≤ θ ∧ θ ≤ 1 / 2 ∧
      ε * (3 * r₀ + 3 * (S.stateRadius / 2 / 4) + 2 * S.field.bound) ≤ S.stateRadius / 2 / 4 ∧
      ∀ N : ℕ, ∀ k ≤ N,
      ∀ Y ∈ formalRoom S (ρ₀ / 2 - k * (ρ₀ / (4 * ((N : ℝ) + 1)))) η₀,
      ∀ u : ℂ, ‖u‖ < r₀ - k * (r₀ / (2 * ((N : ℝ) + 1))) →
      ‖formalTransform S k Y u‖ ≤ (Cf * ((N : ℝ) + 1)) ^ k *
        fiberGevreyMajorant ε θ S.field.bound (S.stateRadius / 2) r₀ k := by
  obtain ⟨Ks, hKs, hslope⟩ := formal_slope_gevrey S hρ₀ hρS hρ1 hη₀ hηS
  have han := formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS
  set B := S.field.bound with hBdef
  set s := S.stateRadius / 2 with hsdef
  set W := profileWeightSum S.slow with hWdef
  have hB : 0 < B := S.field.bound_positive
  have hS0 : 0 < S.stateRadius := S.stateRadius_positive
  have hs : 0 < s := by positivity
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set ε := (s / 4) / (3 * r₀ + 3 * (s / 4) + 2 * B) with hεdef
  have hε0 : 0 < ε := by positivity
  have hεs : ε * (3 * r₀ + 3 * (s / 4) + 2 * B) ≤ s / 4 :=
    le_of_eq (div_mul_cancel₀ _ (ne_of_gt (by positivity)))
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]; linarith
  set A := 2 * W + 2 * Ks + 2 with hAdef
  have hA : 2 ≤ A := by rw [hAdef]; linarith
  set Cf := 8 * A / ε with hCdef
  have hCε : Cf * ε = 8 * A := by rw [hCdef]; field_simp
  have hC1 : 1 ≤ Cf := by rw [hCdef, le_div_iff₀ hε0]; nlinarith
  have hC0 : 0 < Cf := by linarith
  set θ := Ks / Cf with hθdef
  have hθ0 : 0 ≤ θ := div_nonneg hKs.le hC0.le
  have hθ : θ ≤ 1 / 2 := by
    rw [hθdef, div_le_iff₀ hC0]
    have : 16 * Ks ≤ Cf := by
      rw [hCdef, le_div_iff₀ hε0]; nlinarith
    linarith
  refine ⟨Cf, ε, θ, hC1, hε0.le, hθ0, hθ, hεs, ?_⟩
  obtain ⟨hμnn, hμsum⟩ := fiberGevreyMajorant_bound hs hB.le hr₀.le hε0.le hθ0 hθ hεs
  set μ := fiberGevreyMajorant ε θ B s r₀ with hμdef
  intro N
  set δ := ρ₀ / (4 * ((N : ℝ) + 1)) with hδdef
  set γ := r₀ / (2 * ((N : ℝ) + 1)) with hγdef
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hδ : 0 < δ := by positivity
  have hγ : 0 < γ := by positivity
  have hNδ : ((N : ℝ) + 1) * δ = ρ₀ / 4 := by rw [hδdef]; field_simp
  have hNγ : ((N : ℝ) + 1) * γ = r₀ / 2 := by rw [hγdef]; field_simp
  -- rooms
  have hroomsub : ∀ {i k : ℕ}, i ≤ k → formalRoom S (ρ₀ / 2 - k * δ) η₀ ⊆
      formalRoom S (ρ₀ / 2 - i * δ) η₀ := fun {i k} hik => formalRoom_mono S (by
        have : (i : ℝ) ≤ k := by exact_mod_cast hik
        nlinarith)
  have hroomtop : ∀ k : ℕ, formalRoom S (ρ₀ / 2 - k * δ) η₀ ⊆ formalRoom S ρ₀ η₀ :=
    fun k => formalRoom_mono S (by nlinarith [mul_nonneg (Nat.cast_nonneg k) hδ.le])
  have hroomhalf : ∀ k : ℕ, formalRoom S (ρ₀ / 2 - k * δ) η₀ ⊆ formalRoom S (ρ₀ / 2) η₀ :=
    fun k => formalRoom_mono S (by nlinarith [mul_nonneg (Nat.cast_nonneg k) hδ.le])
  have hr₀S' : r₀ < S.stateRadius / 4 := by linarith
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk Y hY u hu
    cases k with
    | zero =>
      rw [formalTransform_zero, hμdef, fiberGevreyMajorant_zero]
      simp only [pow_zero, one_mul]
      have : ‖u‖ < r₀ := by simpa using hu
      exact this.le
    | succ k =>
      have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      set Λ : ℕ → ℝ := fun i => (Cf * ((N : ℝ) + 1)) ^ i with hΛdef
      have hΛ0 : ∀ i, 0 ≤ Λ i := fun i => by positivity
      -- the induction hypothesis on the rooms of order `i ≤ k`
      have hIH : ∀ i ≤ k, ∀ Y' ∈ formalRoom S (ρ₀ / 2 - i * δ) η₀, ∀ u' : ℂ,
          ‖u'‖ < r₀ - i * γ → ‖formalTransform S i Y' u'‖ ≤ Λ i * μ i :=
        fun i hi Y' hY' u' hu' => ih i (by omega) (by omega) Y' hY' u' hu'
      -- radii
      set rk1 := r₀ - ((k + 1 : ℕ) : ℝ) * γ with hrk1
      have hrk1pos : 0 < rk1 := by
        rw [hrk1]; push_cast; nlinarith
      have hrk1le : rk1 ≤ r₀ := by rw [hrk1]; nlinarith [mul_nonneg (Nat.cast_nonneg (k + 1)) hγ.le]
      have hYk1 : Y ∈ formalRoom S (ρ₀ / 2 - ((k + 1 : ℕ) : ℝ) * δ) η₀ := hY
      -- bound of the right side on the disk of radius `rk1`
      set T := ∑ m ∈ Finset.range (k + 1), B / s ^ m *
        ((∑ i ∈ Finset.range (k + 1), C (if i = 0 then 0 else μ i) * X ^ i) ^ m).coeff k
        with hTdef
      have hT0 : 0 ≤ T := by
        refine Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) ?_
        refine poly_majorant_facts.2.1 _ (fun n => ?_) m k
        rw [Polynomial.finset_sum_coeff]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs <;> first | exact le_rfl | exact hμnn i
      set G := ∑ i ∈ Finset.range (k + 1), θ ^ (k - i) * μ i with hGdef
      have hG0 : 0 ≤ G := Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hθ0 _) (hμnn i)
      have hμk := hμnn k
      have hRHS : ∀ u' ∈ ball (0 : ℂ) rk1,
          ‖formalTransformRHS S (formalTransform S) k Y u'‖ ≤
            ((N : ℝ) + 1) * Λ k * A * (μ k + G + T) := by
        intro u' hu'
        rw [mem_ball_zero_iff] at hu'
        have hu'k : ∀ i ≤ k, ‖u'‖ < r₀ - i * γ := fun i hi => by
          have : (i : ℝ) ≤ k := by exact_mod_cast hi
          calc ‖u'‖ < rk1 := hu'
            _ ≤ r₀ - i * γ := by rw [hrk1]; push_cast; nlinarith
        have hu'r : ‖u'‖ ≤ S.stateRadius / 4 := by linarith
        -- forcing
        have hF := formal_forcing_bound_center S (ρ := ρ₀) (η := η₀) hρS hηS k
          (a := fun i => formalTransform S i Y u') (M := fun i => Λ i * μ i)
          (by simp only [formalTransform_zero]; exact hu'r)
          (fun i hi _ => hIH i hi Y (hroomsub (i := i) (k := k + 1) (by omega) hYk1) u' (hu'k i hi))
          (hroomtop _ hYk1)
        have hFT : ‖formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) k Y' u' h)
            k Y‖ ≤ Λ k * T := by
          unfold formalForcing formalTransformTrunc
          refine hF.trans (le_of_eq ?_)
          rw [hTdef, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have e : (∑ i ∈ Finset.range (k + 1), C (if i = 0 then 0 else Λ i * μ i) * X ^ i) =
              ∑ i ∈ Finset.range (k + 1),
                C ((Cf * ((N : ℝ) + 1)) ^ i * (if i = 0 then 0 else μ i)) * X ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp [hΛdef]
          rw [e, coeff_pow_scaled_sum (fun i => if i = 0 then 0 else μ i)
            (Cf * ((N : ℝ) + 1)) k m]
          simp only [hΛdef]
          ring
        -- Euler term
        have hEu : ‖formalEuler S (fun Y' => formalTransform S k Y' u') Y‖ ≤
            2 * W * ((N : ℝ) + 1) * (Λ k * μ k) := by
          have hρk : δ ≤ ρ₀ / 2 - k * δ := by nlinarith
          have hY' : Y ∈ formalRoom S (ρ₀ / 2 - k * δ - δ) η₀ := by
            have e : ρ₀ / 2 - ((k + 1 : ℕ) : ℝ) * δ = ρ₀ / 2 - k * δ - δ := by push_cast; ring
            rw [← e]; exact hYk1
          have hanY : AnalyticOnNhd ℂ (fun Y' => formalTransform S k Y' u')
              (formalRoom S (ρ₀ / 2 - k * δ) η₀) := by
            intro Y' hY''
            have h1 := (han k).1 (Y', u') ⟨hroomtop k hY'', by
              rw [mem_ball_zero_iff]; linarith⟩
            have h2 : AnalyticAt ℂ (fun Y'' : FormalPoint S => (Y'', u')) Y' :=
              analyticAt_id.prod analyticAt_const
            exact h1.comp_of_eq h2 rfl
          have h := formal_euler_cauchy S hδ hρk hanY
            (fun Y' hY'' => hIH k le_rfl Y' hY'' u' (hu'k k le_rfl)) Y hY'
          have h2 : W * (ρ₀ / 2 - k * δ) * (Λ k * μ k) ≤ W * (ρ₀ / 2) * (Λ k * μ k) := by
            have : 0 ≤ W * (Λ k * μ k) := mul_nonneg hW (mul_nonneg (hΛ0 k) hμk)
            nlinarith [mul_nonneg this (mul_nonneg (Nat.cast_nonneg k) hδ.le)]
          calc _ ≤ W * (ρ₀ / 2 - k * δ) * (Λ k * μ k) / δ := h
            _ ≤ W * (ρ₀ / 2) * (Λ k * μ k) / δ := div_le_div_of_nonneg_right h2 hδ.le
            _ = 2 * W * ((N : ℝ) + 1) * (Λ k * μ k) := by rw [hδdef]; field_simp; ring
        have hkT : ‖(k : ℂ) * formalTransform S k Y u'‖ ≤ ((N : ℝ) + 1) * (Λ k * μ k) := by
          rw [norm_mul, Complex.norm_natCast]
          have := hIH k le_rfl Y (hroomsub (i := k) (k := k + 1) (by omega) hYk1) u' (hu'k k le_rfl)
          have hk' : (k : ℝ) ≤ (N : ℝ) + 1 := by linarith
          exact mul_le_mul hk' this (norm_nonneg _) (by linarith)
        -- slope convolution
        have hSl : ‖∑ l ∈ Finset.range (k + 1), formalSlope S (k - l) Y *
            (u' * deriv (formalTransform S l Y) u')‖ ≤
            2 * Ks * ((N : ℝ) + 1) * Λ k * G := by
          refine (norm_sum_le _ _).trans ?_
          rw [hGdef, Finset.mul_sum]
          refine Finset.sum_le_sum fun l hl => ?_
          have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          have hs' := hslope (k - l) Y (hroomhalf _ hYk1)
          -- the derivative in `u`
          have hrl : rk1 + γ ≤ r₀ - l * γ := by
            have : (l : ℝ) ≤ k := by exact_mod_cast hlk
            rw [hrk1]; push_cast; nlinarith
          have hdiff : DifferentiableOn ℂ (formalTransform S l Y) (ball 0 (r₀ - l * γ)) := by
            intro v hv
            rw [mem_ball_zero_iff] at hv
            have h1 := (han l).1 (Y, v) ⟨hroomtop _ (hroomsub (i := l) (k := k + 1) (by omega) hYk1), by
              rw [mem_ball_zero_iff]
              have : 0 ≤ (l : ℝ) * γ := mul_nonneg (Nat.cast_nonneg l) hγ.le
              linarith⟩
            have h2 : AnalyticAt ℂ (fun w : ℂ => (Y, w)) v := analyticAt_const.prod analyticAt_id
            exact (h1.comp_of_eq h2 rfl).differentiableAt.differentiableWithinAt
          have hder := norm_deriv_le_of_ball hdiff
            (fun v hv => hIH l hlk Y (hroomsub (i := l) (k := k + 1) (by omega) hYk1) v (mem_ball_zero_iff.mp hv))
            (u := u') (by rw [mem_ball_zero_iff]; linarith)
          rw [sub_zero] at hder
          have hgap : γ ≤ r₀ - l * γ - ‖u'‖ := by linarith
          have hlμ : 0 ≤ Λ l * μ l := mul_nonneg (hΛ0 l) (hμnn l)
          have hud : ‖u' * deriv (formalTransform S l Y) u'‖ ≤ 2 * ((N : ℝ) + 1) * (Λ l * μ l) := by
            rw [norm_mul]
            calc ‖u'‖ * ‖deriv (formalTransform S l Y) u'‖
                ≤ r₀ * ((Λ l * μ l) / γ) := by
                  refine mul_le_mul (by linarith) (hder.trans ?_) (norm_nonneg _) hr₀.le
                  exact div_le_div_of_nonneg_left hlμ hγ hgap
              _ = 2 * ((N : ℝ) + 1) * (Λ l * μ l) := by rw [hγdef]; field_simp
          -- the slope factor
          have hfac : ((k - l).factorial : ℝ) ≤ ((N : ℝ) + 1) ^ (k - l) := by
            have h1 : ((k - l).factorial : ℝ) ≤ ((k - l : ℕ) : ℝ) ^ (k - l) := by
              exact_mod_cast Nat.factorial_le_pow (k - l)
            have h2 : ((k - l : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
              have : k - l ≤ N := by omega
              have : ((k - l : ℕ) : ℝ) ≤ N := by exact_mod_cast this
              linarith
            exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _)
          have hsl : ‖formalSlope S (k - l) Y‖ ≤ Ks * (Ks * ((N : ℝ) + 1)) ^ (k - l) := by
            calc _ ≤ Ks ^ (k - l + 1) * ((k - l).factorial : ℝ) := hs'
              _ ≤ Ks ^ (k - l + 1) * ((N : ℝ) + 1) ^ (k - l) :=
                  mul_le_mul_of_nonneg_left hfac (by positivity)
              _ = Ks * (Ks * ((N : ℝ) + 1)) ^ (k - l) := by rw [mul_pow, pow_succ]; ring
          have hscale : Ks ^ (k - l) * (Cf * ((N : ℝ) + 1)) ^ l * ((N : ℝ) + 1) ^ (k - l) =
              θ ^ (k - l) * (Cf * ((N : ℝ) + 1)) ^ k := by
            rw [hθdef, div_pow, mul_pow, mul_pow]
            have hCk : Cf ^ k = Cf ^ (k - l) * Cf ^ l := by rw [← pow_add]; congr 1; omega
            have hNk : ((N : ℝ) + 1) ^ k = ((N : ℝ) + 1) ^ (k - l) * ((N : ℝ) + 1) ^ l := by
              rw [← pow_add]; congr 1; omega
            rw [hCk, hNk]
            field_simp
          rw [norm_mul]
          calc ‖formalSlope S (k - l) Y‖ * ‖u' * deriv (formalTransform S l Y) u'‖
              ≤ (Ks * (Ks * ((N : ℝ) + 1)) ^ (k - l)) * (2 * ((N : ℝ) + 1) * (Λ l * μ l)) :=
                mul_le_mul hsl hud (norm_nonneg _) (by positivity)
            _ = 2 * Ks * ((N : ℝ) + 1) *
                  (Ks ^ (k - l) * (Cf * ((N : ℝ) + 1)) ^ l * ((N : ℝ) + 1) ^ (k - l)) * μ l := by
                simp only [hΛdef]; rw [mul_pow]; ring
            _ = 2 * Ks * ((N : ℝ) + 1) * Λ k * (θ ^ (k - l) * μ l) := by
                rw [hscale]; simp only [hΛdef]; ring
        -- combine
        unfold formalTransformRHS
        have hΛk := hΛ0 k
        calc _ ≤ ‖formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) k Y' u' h)
                k Y‖ + (‖formalEuler S (fun Y' => formalTransform S k Y' u') Y‖ +
                ‖(k : ℂ) * formalTransform S k Y u'‖) +
                ‖∑ l ∈ Finset.range (k + 1), formalSlope S (k - l) Y *
                  (u' * deriv (formalTransform S l Y) u')‖ := by
              have h1 := norm_sub_le
                (formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) k Y' u' h) k Y -
                  (formalEuler S (fun Y' => formalTransform S k Y' u') Y -
                    (k : ℂ) * formalTransform S k Y u'))
                (∑ l ∈ Finset.range (k + 1), formalSlope S (k - l) Y *
                  (u' * deriv (formalTransform S l Y) u'))
              have h2 := norm_sub_le
                (formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) k Y' u' h) k Y)
                (formalEuler S (fun Y' => formalTransform S k Y' u') Y -
                    (k : ℂ) * formalTransform S k Y u')
              have h3 := norm_sub_le (formalEuler S (fun Y' => formalTransform S k Y' u') Y)
                ((k : ℂ) * formalTransform S k Y u')
              linarith
          _ ≤ Λ k * T + (2 * W * ((N : ℝ) + 1) * (Λ k * μ k) + ((N : ℝ) + 1) * (Λ k * μ k)) +
                2 * Ks * ((N : ℝ) + 1) * Λ k * G := by gcongr
          _ ≤ ((N : ℝ) + 1) * Λ k * A * (μ k + G + T) := by
              rw [hAdef]
              have h1 : 0 ≤ Λ k * μ k := mul_nonneg hΛk hμk
              have h2 : 0 ≤ Λ k * G := mul_nonneg hΛk hG0
              have h3 : 0 ≤ Λ k * T := mul_nonneg hΛk hT0
              have hNN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
              nlinarith [mul_nonneg hNN h3, mul_nonneg (mul_nonneg hW hN0.le) h2,
                mul_nonneg (mul_nonneg hW hN0.le) h3, mul_nonneg (mul_nonneg hKs.le hN0.le) h1,
                mul_nonneg (mul_nonneg hKs.le hN0.le) h3, mul_nonneg hN0.le h2,
                mul_nonneg (mul_nonneg hW hN0.le) h1]
      -- the inverse of `u ∂_u - 1` and the diagonal
      have hdiffR : DifferentiableOn ℂ (formalTransformRHS S (formalTransform S) k Y)
          (ball 0 rk1) := by
        intro v hv
        rw [mem_ball_zero_iff] at hv
        have h1 := (han k).2 (Y, v) ⟨hroomtop _ hYk1, by rw [mem_ball_zero_iff]; linarith⟩
        have h2 : AnalyticAt ℂ (fun w : ℂ => (Y, w)) v := analyticAt_const.prod analyticAt_id
        exact (h1.comp_of_eq h2 rfl).differentiableAt.differentiableWithinAt
      have hinv := fiberInv_bound hrk1pos hdiffR hRHS u (by rw [mem_ball_zero_iff]; exact hu)
      have hdiag := norm_formalDiagonal_inv_le S (by linarith : ρ₀ / 2 ≤ 1 / 2) (hroomhalf _ hYk1)
      rw [formalTransform_succ, norm_mul, hμdef, fiberGevreyMajorant_succ]
      calc ‖(formalDiagonal S Y)⁻¹‖ * ‖fiberInv (formalTransformRHS S (formalTransform S) k Y) u‖
          ≤ 2 * (4 * (((N : ℝ) + 1) * Λ k * A * (μ k + G + T))) :=
            mul_le_mul hdiag hinv (norm_nonneg _) (by norm_num)
        _ = (Cf * ε) * ((N : ℝ) + 1) * Λ k * (μ k + G + T) := by rw [hCε]; ring
        _ = (Cf * ((N : ℝ) + 1)) ^ (k + 1) * (ε * (μ k + G + T)) := by
            simp only [hΛdef]; rw [pow_succ]; ring

set_option maxHeartbeats 4000000 in
/-- The formal fiber coefficients have Gevrey-1 bounds on a quarter of the
formal room and half the fiber disk. Source: `06-additive.tex:475–560`. -/
theorem formal_transform_gevrey (S : AdditiveASpec) {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ∀ Y ∈ formalRoom S (ρ₀ / 4) η₀, ∀ u : ℂ, ‖u‖ < r₀ / 2 →
      ‖formalTransform S j Y u‖ ≤ K ^ (j + 1) * (j.factorial : ℝ) := by
  obtain ⟨Cf, ε, θ, hC1, hε0, hθ0, hθ, hεs, main⟩ :=
    formal_transform_scaled S hρ₀ hρS hρ1 hη₀ hηS hr₀ hr₀S
  set s := S.stateRadius / 2 with hsdef
  have hs : 0 < s := by have := S.stateRadius_positive; positivity
  obtain ⟨hμnn, hμsum⟩ := fiberGevreyMajorant_bound hs S.field.bound_positive.le hr₀.le hε0 hθ0
    hθ hεs
  set μ := fiberGevreyMajorant ε θ S.field.bound s r₀ with hμdef
  have hμle : ∀ j, μ j ≤ r₀ + s := by
    intro j
    cases j with
    | zero => rw [hμdef, fiberGevreyMajorant_zero]; linarith
    | succ j =>
      have h1 : μ (j + 1) ≤ ∑ k ∈ Finset.Ico 1 (j + 1 + 1), μ k :=
        Finset.single_le_sum (fun i _ => hμnn i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      linarith [hμsum (j + 1)]
  set K := Real.exp 1 * Cf * (1 + r₀ + s) with hKdef
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  refine ⟨K, by positivity, fun j Y hY u hu => ?_⟩
  have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hYj : Y ∈ formalRoom S (ρ₀ / 2 - j * (ρ₀ / (4 * ((j : ℝ) + 1)))) η₀ := by
    refine formalRoom_mono S ?_ hY
    have : (j : ℝ) * (ρ₀ / (4 * ((j : ℝ) + 1))) ≤ ρ₀ / 4 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have huj : ‖u‖ < r₀ - j * (r₀ / (2 * ((j : ℝ) + 1))) := by
    have : (j : ℝ) * (r₀ / (2 * ((j : ℝ) + 1))) ≤ r₀ / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have ha := main j j le_rfl Y hYj u huj
  have hexp : ∀ n : ℕ, Real.exp (n : ℝ) = Real.exp 1 ^ n := fun n => by
    rw [← Real.exp_nat_mul]; ring_nf
  have hfac : ((j : ℝ) + 1) ^ j ≤ Real.exp 1 ^ (j + 1) * (j.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (j : ℝ) + 1) hj1 j
    rw [div_le_iff₀ (by positivity)] at h
    rw [← hexp]; push_cast; exact h
  have hrs1 : r₀ + s ≤ (1 + r₀ + s) ^ (j + 1) := by
    calc r₀ + s ≤ 1 + r₀ + s := by linarith
      _ = (1 + r₀ + s) ^ 1 := (pow_one _).symm
      _ ≤ (1 + r₀ + s) ^ (j + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hCj : Cf ^ j ≤ Cf ^ (j + 1) := pow_le_pow_right₀ hC1 (by omega)
  calc ‖formalTransform S j Y u‖ ≤ (Cf * ((j : ℝ) + 1)) ^ j * μ j := ha
    _ ≤ Cf ^ j * ((j : ℝ) + 1) ^ j * (r₀ + s) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hμle j) (by positivity)
    _ ≤ Cf ^ (j + 1) * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) * (1 + r₀ + s) ^ (j + 1) := by
        gcongr
    _ = K ^ (j + 1) * (j.factorial : ℝ) := by rw [hKdef, mul_pow, mul_pow]; ring

end Hilbert16.AdditiveA
