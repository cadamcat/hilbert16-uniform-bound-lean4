import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.PowerAnnuli.OrdinaryBall
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# The near-root box factor has its larger ball

With an ordinary-ball room of the annulus factor and the ordinary block
rescaled by `s₀ = R/ρ`, the ball of radius `2R` around the box center lies in
the box factor domain.
Source: 10-terminal.tex:196-252, 404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

private theorem fin_last_eq (n : ℕ) : (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) := by
  ext
  simp [Fin.last, Fin.natAdd]

private theorem nearRootCenter_last (N : AnnulusData P ε) (s₀ : ℝ) (c : ComplexSpace N.factor.ordinaryCount) :
    nearRootCenter N s₀ c (Fin.last _) = 1 := by
  have hl : (Fin.last (nrOrdCount N + N.profiles.count) : Fin (nrOrdCount N + N.profiles.count + 1)) =
      Fin.natAdd (nrOrdCount N + N.profiles.count) (0 : Fin 1) := fin_last_eq _
  change (Fin.append (Fin.append (Fin.append ((s₀ : ℂ) • c) 0) 0) (fun _ : Fin 1 => (1 : ℂ))) (Fin.last _) = 1
  rw [hl, Fin.append_right]

private theorem nearRootCenter_ord (N : AnnulusData P ε) (s₀ : ℝ) (c : ComplexSpace N.factor.ordinaryCount)
    (i : Fin N.factor.ordinaryCount) :
    nearRootCenter N s₀ c (Fin.castAdd 1 (Fin.castAdd N.profiles.count (Fin.castAdd N.profiles.count i))) =
      (s₀ : ℂ) * c i := by
  change (Fin.append (Fin.append (Fin.append ((s₀ : ℂ) • c) 0) 0) (fun _ : Fin 1 => (1 : ℂ)))
    (Fin.castAdd 1 (Fin.castAdd N.profiles.count (Fin.castAdd N.profiles.count i))) = (s₀ : ℂ) * c i
  simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul]

private theorem nearRootCenter_ord_prof (N : AnnulusData P ε) (s₀ : ℝ) (c : ComplexSpace N.factor.ordinaryCount)
    (j : Fin N.profiles.count) :
    nearRootCenter N s₀ c (Fin.castAdd 1 (Fin.castAdd N.profiles.count (Fin.natAdd N.factor.ordinaryCount j))) = 0 := by
  change (Fin.append (Fin.append (Fin.append ((s₀ : ℂ) • c) 0) 0) (fun _ : Fin 1 => (1 : ℂ)))
    (Fin.castAdd 1 (Fin.castAdd N.profiles.count (Fin.natAdd N.factor.ordinaryCount j))) = 0
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]

private theorem nearRootCenter_prof (N : AnnulusData P ε) (s₀ : ℝ) (c : ComplexSpace N.factor.ordinaryCount)
    (j : Fin N.profiles.count) :
    nearRootCenter N s₀ c (Fin.castAdd 1 (Fin.natAdd (nrOrdCount N) j)) = 0 := by
  change (Fin.append (Fin.append (Fin.append ((s₀ : ℂ) • c) 0) 0) (fun _ : Fin 1 => (1 : ℂ)))
    (Fin.castAdd 1 (Fin.natAdd (nrOrdCount N) j)) = 0
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]

private theorem nearRootArg_last (N : AnnulusData P ε) (s₀ : ℝ)
    (w : ComplexSpace (nrOrdCount N + N.profiles.count + 1)) :
    nearRootArg N s₀ w (Fin.last _) = 0 := by
  have hl : (Fin.last (N.factor.ordinaryCount + N.profiles.count) :
      Fin (N.factor.ordinaryCount + N.profiles.count + 1)) =
      Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1) := fin_last_eq _
  change (Fin.append (Fin.append ((s₀⁻¹ : ℂ) • fun i => argOrdC w (Fin.castAdd N.profiles.count i))
    (fun j => (argProfC w j + argOrdC w (Fin.natAdd N.factor.ordinaryCount j)) *
      w (Fin.last _) ^ (((N.profiles.statePower j : ℝ)) : ℂ)))
    (fun _ : Fin 1 => (0 : ℂ))) (Fin.last _) = 0
  rw [hl, Fin.append_right]

private theorem argOrdC_nearRootArg (N : AnnulusData P ε) (s₀ : ℝ)
    (w : ComplexSpace (nrOrdCount N + N.profiles.count + 1)) (i : Fin N.factor.ordinaryCount) :
    argOrdC (nearRootArg N s₀ w) i =
      (s₀⁻¹ : ℂ) * argOrdC w (Fin.castAdd N.profiles.count i) := by
  change (Fin.append (Fin.append ((s₀⁻¹ : ℂ) • fun i => argOrdC w (Fin.castAdd N.profiles.count i))
    (fun j => (argProfC w j + argOrdC w (Fin.natAdd N.factor.ordinaryCount j)) *
      w (Fin.last _) ^ (((N.profiles.statePower j : ℝ)) : ℂ)))
    (fun _ : Fin 1 => (0 : ℂ))) (Fin.castAdd 1 (Fin.castAdd N.profiles.count i)) = _
  simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul]

private theorem argProfC_nearRootArg (N : AnnulusData P ε) (s₀ : ℝ)
    (w : ComplexSpace (nrOrdCount N + N.profiles.count + 1)) (j : Fin N.profiles.count) :
    argProfC (nearRootArg N s₀ w) j =
      (argProfC w j + argOrdC w (Fin.natAdd N.factor.ordinaryCount j)) *
        w (Fin.last _) ^ (((N.profiles.statePower j : ℝ)) : ℂ) := by
  change (Fin.append (Fin.append ((s₀⁻¹ : ℂ) • fun i => argOrdC w (Fin.castAdd N.profiles.count i))
    (fun j => (argProfC w j + argOrdC w (Fin.natAdd N.factor.ordinaryCount j)) *
      w (Fin.last _) ^ (((N.profiles.statePower j : ℝ)) : ℂ)))
    (fun _ : Fin 1 => (0 : ℂ))) (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j)) = _
  simp only [Fin.append_left, Fin.append_right]

private lemma pi_norm_lt_iff_fin {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (x : Fin n → E) {r : ℝ} (hr : 0 < r) :
    ‖x‖ < r ↔ ∀ i, ‖x i‖ < r := by
  by_cases hne : Nonempty (Fin n)
  · have : Nonempty (Fin n) := hne
    exact pi_norm_lt_iff hr
  · have : IsEmpty (Fin n) := ⟨fun i => hne ⟨i⟩⟩
    constructor
    · intro _ i
      exact isEmptyElim i
    · intro _
      have hx : x = 0 := by
        funext i
        exact isEmptyElim i
      rw [hx]
      simpa using hr

private lemma norm_cpow_statePower_le (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 4)
    {β B : ℝ} (hB : |β| ≤ B) :
    ‖ζ ^ (β : ℂ)‖ ≤ Real.exp B := by
  have hζ_lower : 3 / 4 ≤ ‖ζ‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖ζ‖ ≤ ‖1 - ζ‖ := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_sub_rev 1 ζ, norm_one] at h1
    linarith
  have hζ_pos : 0 < ‖ζ‖ := by linarith
  have hζ_le : ‖ζ‖ ≤ 5 / 4 := by
    have h1 : ‖ζ‖ ≤ ‖ζ - 1‖ + ‖(1 : ℂ)‖ := by
      have := norm_add_le (ζ - 1) 1
      simpa using this
    rw [norm_one] at h1
    linarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have hζ_lt_e : ‖ζ‖ ≤ Real.exp 1 := by linarith
  have hlog_le : Real.log ‖ζ‖ ≤ 1 := by
    have := Real.log_le_log hζ_pos hζ_lt_e
    rwa [Real.log_exp] at this
  have heinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have h2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [h2]
    exact (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h2e
  have he_le_ζ : Real.exp (-1) ≤ ‖ζ‖ := by linarith
  have hle_log : -1 ≤ Real.log ‖ζ‖ := by
    have := Real.log_le_log (Real.exp_pos (-1)) he_le_ζ
    rwa [Real.log_exp] at this
  have habs_log : |Real.log ‖ζ‖| ≤ 1 := abs_le.mpr ⟨hle_log, hlog_le⟩
  have hprod : Real.log ‖ζ‖ * β ≤ B := by
    have h1 : Real.log ‖ζ‖ * β ≤ |Real.log ‖ζ‖ * β| := le_abs_self _
    have h2 : |Real.log ‖ζ‖ * β| = |Real.log ‖ζ‖| * |β| := abs_mul _ _
    have h3 : |Real.log ‖ζ‖| * |β| ≤ 1 * B := mul_le_mul habs_log hB (abs_nonneg _) zero_le_one
    linarith
  rw [Complex.norm_cpow_real, Real.rpow_def_of_pos hζ_pos]
  exact Real.exp_le_exp.mpr hprod

/- Proof sketch. Let `w` with `‖w - nearRootCenter N (R/ρ) c‖ < 2R` (sup norm;
split blocks with `pi_norm_lt_iff`, `Fin.addCases`). State: `‖w last - 1‖ < 2R ≤ 1/4`,
so `w last ∈ ball 1 (1/2)`. For `nearRootArg N (R/ρ) w ∈ ordBallSet c (2ρ) (2r)`:
ordinary block `(R/ρ)⁻¹ • ω'` with `‖ω' - (R/ρ) • c‖ < 2R` gives
`‖(R/ρ)⁻¹ • ω' - c‖ < 2ρ` (`norm_smul`); profile block `(Y_j + χ'_j) * ζ ^ β_j`
with `‖Y_j‖, ‖χ'_j‖ < 2R` and `ζ = w last`, `‖ζ - 1‖ < 1/4`: `‖ζ ^ (β : ℂ)‖ = ‖ζ‖ ^ β`
(`Complex.norm_cpow_eq_rpow_re_of_pos` / `Complex.norm_cpow_of_ne_zero` with
real exponent) `≤ (4/3) ^ |β| ≤ exp |β| ≤ exp B`, so the entry has norm
`< 4 R exp B ≤ 2 r`; state slot `0`, and `0 < r` from `hRr`. Conclude with `hdom`. -/
theorem nearRoot_larger_room (N : AnnulusData P ε) {c : ComplexSpace N.factor.ordinaryCount}
    {ρ r R B : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hR8 : R ≤ 1 / 8)
    (hB : ∀ j, |(N.profiles.statePower j : ℝ)| ≤ B) (hRr : 2 * R * Real.exp B ≤ r)
    (hdom : ordBallSet (r := N.profiles.count) c (2 * ρ) (2 * r) ⊆ N.factor.field.domain) :
    ball (nearRootCenter N (R / ρ) c) (2 * R) ⊆ nearRootDomain N (R / ρ) := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  set s₀ : ℝ := R / ρ with hs₀_def
  have hs₀_pos : 0 < s₀ := div_pos hR hρ
  have hs₀_ne : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₀_pos.ne'
  have hs₀_inv_norm : ‖(s₀⁻¹ : ℂ)‖ = ρ / R := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hs₀_pos.le, hs₀_def, inv_div]
  have hR_le_quarter : 2 * R ≤ 1 / 4 := by linarith
  have hr_pos : 0 < r := by
    have hpos : 0 < 2 * R * Real.exp B := mul_pos (by linarith) (Real.exp_pos B)
    linarith
  have h_coord (l : Fin (nrOrdCount N + N.profiles.count + 1)) :
      ‖w l - nearRootCenter N s₀ c l‖ < 2 * R :=
    calc ‖w l - nearRootCenter N s₀ c l‖ = ‖(w - nearRootCenter N s₀ c) l‖ := rfl
      _ ≤ ‖w - nearRootCenter N s₀ c‖ := norm_le_pi_norm _ _
      _ < 2 * R := hw
  have h_last : ‖w (Fin.last _) - 1‖ < 2 * R := by
    have h := h_coord (Fin.last _)
    rwa [nearRootCenter_last] at h
  have hw_last_ball : w (Fin.last _) ∈ ball (1 : ℂ) (1 / 2) := by
    rw [mem_ball, dist_eq_norm]
    linarith [h_last, hR_le_quarter]
  refine ⟨hw_last_ball, hdom ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [pi_norm_lt_iff_fin _ (by linarith)]
    intro i
    simp only [Pi.sub_apply]
    rw [argOrdC_nearRootArg]
    have hdiff : (s₀⁻¹ : ℂ) * argOrdC w (Fin.castAdd N.profiles.count i) - c i =
        (s₀⁻¹ : ℂ) * (argOrdC w (Fin.castAdd N.profiles.count i) - (s₀ : ℂ) * c i) := by
      calc (s₀⁻¹ : ℂ) * argOrdC w (Fin.castAdd N.profiles.count i) - c i
        _ = (s₀⁻¹ : ℂ) * argOrdC w (Fin.castAdd N.profiles.count i) - (1 : ℂ) * c i := by rw [one_mul]
        _ = (s₀⁻¹ : ℂ) * argOrdC w (Fin.castAdd N.profiles.count i) - ((s₀⁻¹ : ℂ) * (s₀ : ℂ)) * c i := by
          rw [inv_mul_cancel₀ hs₀_ne]
        _ = (s₀⁻¹ : ℂ) * (argOrdC w (Fin.castAdd N.profiles.count i) - (s₀ : ℂ) * c i) := by ring
    rw [hdiff, norm_mul, hs₀_inv_norm]
    have hstep : ‖argOrdC w (Fin.castAdd N.profiles.count i) - (s₀ : ℂ) * c i‖ < 2 * R := by
      have h := h_coord (Fin.castAdd 1 (Fin.castAdd N.profiles.count (Fin.castAdd N.profiles.count i)))
      rwa [nearRootCenter_ord] at h
    calc (ρ / R) * ‖argOrdC w (Fin.castAdd N.profiles.count i) - (s₀ : ℂ) * c i‖
      _ < (ρ / R) * (2 * R) := mul_lt_mul_of_pos_left hstep (div_pos hρ hR)
      _ = 2 * ρ := by
        have : (ρ / R) * (2 * R) = 2 * ρ * (R⁻¹ * R) := by ring
        rw [this, inv_mul_cancel₀ hR.ne', mul_one]
  · rw [pi_norm_lt_iff_fin _ (by linarith)]
    intro j
    rw [argProfC_nearRootArg]
    have hY : ‖argProfC w j‖ < 2 * R := by
      have h := h_coord (Fin.castAdd 1 (Fin.natAdd (nrOrdCount N) j))
      rwa [nearRootCenter_prof, sub_zero] at h
    have hχ : ‖argOrdC w (Fin.natAdd N.factor.ordinaryCount j)‖ < 2 * R := by
      have h := h_coord (Fin.castAdd 1 (Fin.castAdd N.profiles.count (Fin.natAdd N.factor.ordinaryCount j)))
      rwa [nearRootCenter_ord_prof, sub_zero] at h
    have hsum : ‖argProfC w j + argOrdC w (Fin.natAdd N.factor.ordinaryCount j)‖ < 4 * R := by
      calc ‖argProfC w j + argOrdC w (Fin.natAdd N.factor.ordinaryCount j)‖
        _ ≤ ‖argProfC w j‖ + ‖argOrdC w (Fin.natAdd N.factor.ordinaryCount j)‖ := norm_add_le _ _
        _ < 2 * R + 2 * R := add_lt_add hY hχ
        _ = 4 * R := by ring
    have hζ_bound : ‖w (Fin.last _) - 1‖ ≤ 1 / 4 := by linarith [h_last, hR_le_quarter]
    have hpow : ‖w (Fin.last _) ^ (((N.profiles.statePower j : ℝ)) : ℂ)‖ ≤ Real.exp B :=
      norm_cpow_statePower_le (w (Fin.last _)) hζ_bound (hB j)
    calc ‖(argProfC w j + argOrdC w (Fin.natAdd N.factor.ordinaryCount j)) *
            w (Fin.last _) ^ (((N.profiles.statePower j : ℝ)) : ℂ)‖
      _ = ‖argProfC w j + argOrdC w (Fin.natAdd N.factor.ordinaryCount j)‖ *
            ‖w (Fin.last _) ^ (((N.profiles.statePower j : ℝ)) : ℂ)‖ := norm_mul _ _
      _ ≤ ‖argProfC w j + argOrdC w (Fin.natAdd N.factor.ordinaryCount j)‖ * Real.exp B :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ < (4 * R) * Real.exp B := mul_lt_mul_of_pos_right hsum (Real.exp_pos B)
      _ = 2 * (2 * R * Real.exp B) := by ring
      _ ≤ 2 * r := by linarith [hRr]
  · rw [nearRootArg_last, norm_zero]
    linarith [hr_pos]

end Hilbert16.PowerAnnuli
