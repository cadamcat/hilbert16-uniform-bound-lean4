import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Long.LongLayer
import Hilbert16.PowerAnnuli.Long.LongMain
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
/-!
# Trimmed amplitudes of long passages

The decaying monomials of a long passage, normalized at the left state, at
the clock one trim length inside the end where they are largest: the
coefficient is the end coefficient times `e^{-Δ}` (times `R^{|m-1|}` at the
right end), a profile with nonzero clock power is the end profile times
`e^{-|a| Δ}` (times `R^{|β|}` at the right end), and a time-constant profile
has zero monomial.
Source: 10-terminal.tex:179-194, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

private def longProfAt {ε : ℝ} (N : AnnulusData P ε) (V : PolynomialVectorField)
    (z : Plane) : Space N.profiles.count :=
  N.profiles.value (A.parameter V) (clockAt P V z) (stateAt P V z)

/- Proof sketch. Write `T_s, u_s, T_f, u_f` for the clocks and states at `zs`, `zf` (positive:
`P.positive_clock`, `N.positive_state`), `p = A.parameter V`, `e = m - 1`, `v = log u_s`.
Unfold `lmVal, lmCoef, lmRate, lmSexp` and split `i` by `Fin.cases`.
* `i = 0` (rate one): `lmVal 0 l v = A exp(l + e v)`. Left case (`σ < 0`, so `σ = -1` and
  `l₁ = log T_s - Δ`): `= coefAt zs * exp(-Δ)` (`coefAt = A T u^(m-1)`, `exp_mul_log_zpow`),
  `≤ B exp(-Δ)`. Right case (`σ = 1`, `l₂ = log T_f - Δ`): `= coefAt zf * exp(-Δ) *
  exp(e (log u_s - log u_f))`, `≤ B exp(-Δ) exp(|e| log R)`.
* `i = j.succ`, `aq j = 0`: `lmCoef = 0`, value `0`.
* `i = j.succ`, `aq j ≠ 0`: `lmVal = χ_j exp(a_j l + β_j v)`. Left case (`σ a_j < 0`):
  `= profAt zs j * exp(σ a_j Δ)` (`ScalarProfiles.value`, `exp_mul_log_rpow`), and
  `σ a_j Δ = -|a_j| Δ ≤ -κ Δ`, `|profAt zs j| < ε` (`N.bounds`). Right case (`σ a_j > 0`):
  `= profAt zf j * exp(-σ a_j Δ) * exp(β_j (log u_s - log u_f))`.
Both bounds are at most `(B + ε) * exp((|e| + βsum) log R) * exp(-κ Δ)` since `κ ≤ 1`,
`κ ≤ |a_j|`, `0 ≤ log R`, `Δ ≥ 0`. -/

private theorem long_amp_exp_state_bound {b δ M R : ℝ} (hδ : |δ| ≤ Real.log R)
    (hR : 1 ≤ R) (hb : |b| ≤ M) :
    Real.exp (b * δ) ≤ Real.exp (M * Real.log R) := by
  apply Real.exp_le_exp.mpr
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  calc
    b * δ ≤ |b * δ| := le_abs_self _
    _ = |b| * |δ| := by rw [abs_mul]
    _ ≤ |b| * Real.log R := mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
    _ ≤ M * Real.log R := mul_le_mul_of_nonneg_right hb hlog

private theorem long_amp_exp_decay_bound {r κ Δ : ℝ} (hκ : κ ≤ r) (hΔ : 0 ≤ Δ) :
    Real.exp (-(r * Δ)) ≤ Real.exp (-(κ * Δ)) := by
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hκ) hΔ]

private theorem long_amp_product_bound {c s r B ε X Y : ℝ}
    (hc : |c| ≤ B + ε) (hs : 0 ≤ s) (hr : 0 ≤ r) (hrX : r ≤ X) (hsY : s ≤ Y)
    (hB : 0 ≤ B + ε) (hX : 0 ≤ X) :
    |c * s * r| ≤ (B + ε) * X * Y := by
  have hcr : |c| * r ≤ (B + ε) * X :=
    mul_le_mul hc hrX hr hB
  calc
    |c * s * r| = (|c| * r) * s := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hr]
      ring
    _ ≤ ((B + ε) * X) * s := mul_le_mul_of_nonneg_right hcr hs
    _ ≤ ((B + ε) * X) * Y :=
      mul_le_mul_of_nonneg_left hsY (mul_nonneg hB hX)
    _ = (B + ε) * X * Y := by ring

theorem long_amp_bound {ε : ℝ} (N : AnnulusData P ε) (V : PolynomialVectorField) (zs zf : Plane)
    (hs : Fin.append (A.parameter V) (planeCoordinates zs) ∈ P.region)
    (hf : Fin.append (A.parameter V) (planeCoordinates zf) ∈ P.region)
    (hε0 : 0 ≤ ε) {B R Δ σ κ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 1 ≤ R) (hΔ : 0 ≤ Δ) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1)
    (hκ : ∀ j, N.profiles.clockPower j ≠ 0 → κ ≤ |(N.profiles.clockPower j : ℝ)|)
    (hBs : |coefAt N V zs| ≤ B) (hBf : |coefAt N V zf| ≤ B)
    (hu : |Real.log (stateAt P V zf) - Real.log (stateAt P V zs)| ≤ Real.log R)
    {l₁ l₂ : ℝ} (hl₁ : l₁ = Real.log (clockAt P V zs) + σ * Δ)
    (hl₂ : l₂ = Real.log (clockAt P V zf) - σ * Δ) (i : Fin (N.profiles.count + 1)) :
    |(if σ * (lmRate N.profiles.clockPower i : ℝ) < 0 then
        lmVal N.profiles.clockPower ((N.statePower : ℝ) - 1) (fun j => (N.profiles.statePower j : ℝ))
          (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V)) l₁
          (Real.log (stateAt P V zs)) i else 0)| ≤
        (B + ε) * Real.exp ((|(N.statePower : ℝ) - 1| + ∑ j, |(N.profiles.statePower j : ℝ)|) *
          Real.log R) * Real.exp (-(κ * Δ)) ∧
    |(if σ * (lmRate N.profiles.clockPower i : ℝ) < 0 then 0 else
        lmVal N.profiles.clockPower ((N.statePower : ℝ) - 1) (fun j => (N.profiles.statePower j : ℝ))
          (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V)) l₂
          (Real.log (stateAt P V zs)) i)| ≤
        (B + ε) * Real.exp ((|(N.statePower : ℝ) - 1| + ∑ j, |(N.profiles.statePower j : ℝ)|) *
          Real.log R) * Real.exp (-(κ * Δ)) := by
  let e : ℝ := (N.statePower : ℝ) - 1
  let M : ℝ := |(N.statePower : ℝ) - 1| + ∑ j, |(N.profiles.statePower j : ℝ)|
  let X : ℝ := Real.exp (M * Real.log R)
  let Y : ℝ := Real.exp (-(κ * Δ))
  let δ : ℝ := Real.log (stateAt P V zs) - Real.log (stateAt P V zf)
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have heM : |e| ≤ M := by
    dsimp [e, M]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun j : Fin N.profiles.count => |(N.profiles.statePower j : ℝ)|)
      (fun j _ => abs_nonneg _)]
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hX0 : 0 ≤ X := Real.exp_nonneg _
  have hY0 : 0 ≤ Y := Real.exp_nonneg _
  have hX1 : 1 ≤ X := by
    dsimp [X]
    exact Real.one_le_exp (mul_nonneg hM0 hlogR)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (coefAt N V zs)) hBs
  have hBε : 0 ≤ B + ε := add_nonneg hB0 hε0
  have hcoefExp (z : Plane) (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) :
      N.amplitude (A.parameter V) *
        Real.exp (Real.log (clockAt P V z) + e * Real.log (stateAt P V z)) =
        coefAt N V z := by
    have hT : 0 < clockAt P V z := P.positive_clock _ hz
    have hu : 0 < stateAt P V z := N.positive_state _ hz
    have hpow : Real.exp (e * Real.log (stateAt P V z)) =
        stateAt P V z ^ (N.statePower - 1) := by
      simpa [e] using exp_mul_log_zpow hu N.statePower
    unfold coefAt
    rw [Real.exp_add, Real.exp_log hT, hpow]
    ring
  have hprofExp (z : Plane) (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region)
      (j : Fin N.profiles.count) :
      longProfAt N V z j = N.profiles.coefficient j (A.parameter V) *
        Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (clockAt P V z) +
          (N.profiles.statePower j : ℝ) * Real.log (stateAt P V z)) := by
    unfold longProfAt
    exact profiles_value_eq_exp N.profiles (A.parameter V) (clockAt P V z)
      (stateAt P V z) (P.positive_clock _ hz) (N.positive_state _ hz) j
  have hprofS (j : Fin N.profiles.count) : |longProfAt N V zs j| ≤ ε := by
    have h := (N.bounds _ hs).1 j
    rw [append_castAdd_param] at h
    exact h.le
  have hprofF (j : Fin N.profiles.count) : |longProfAt N V zf j| ≤ ε := by
    have h := (N.bounds _ hf).1 j
    rw [append_castAdd_param] at h
    exact h.le
  have hδ : |δ| ≤ Real.log R := by
    dsimp [δ]
    have hneg : Real.log (stateAt P V zs) - Real.log (stateAt P V zf) =
        -(Real.log (stateAt P V zf) - Real.log (stateAt P V zs)) := by ring
    rw [hneg, abs_neg]
    exact hu
  have hcoeffS : |coefAt N V zs| ≤ B + ε := by linarith [hBs]
  have hcoeffF : |coefAt N V zf| ≤ B + ε := by linarith [hBf]
  have hstateE : Real.exp (e * δ) ≤ X := by
    exact long_amp_exp_state_bound hδ hR heM
  have hdecayOne : Real.exp (-Δ) ≤ Y := by
    simpa [Y] using long_amp_exp_decay_bound (r := 1) (κ := κ) (Δ := Δ) hκ1 hΔ
  constructor
  · by_cases hdec : σ * (lmRate N.profiles.clockPower i : ℝ) < 0
    · rw [if_pos hdec]
      cases i using Fin.cases with
      | zero =>
          have hdec0 : σ * (1 : ℝ) < 0 := by simpa [lmRate] using hdec
          have hσneg : σ = -1 := by
            rcases hσ with hσ | hσ
            · rw [hσ] at hdec0
              norm_num at hdec0
            · exact hσ
          have hvalue :
              lmVal N.profiles.clockPower e (fun j => (N.profiles.statePower j : ℝ))
                (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V))
                l₁ (Real.log (stateAt P V zs)) 0 = coefAt N V zs * Real.exp (-Δ) := by
            simp only [lmVal, lmCoef, lmRate, lmSexp, Fin.cons_zero, Rat.cast_one, one_mul]
            have harg : l₁ + e * Real.log (stateAt P V zs) =
                (Real.log (clockAt P V zs) + e * Real.log (stateAt P V zs)) + (-Δ) := by
              rw [hl₁, hσneg]
              ring
            rw [harg, Real.exp_add]
            calc
              N.amplitude (A.parameter V) *
                  (Real.exp (Real.log (clockAt P V zs) + e * Real.log (stateAt P V zs)) *
                    Real.exp (-Δ)) =
                  (N.amplitude (A.parameter V) *
                    Real.exp (Real.log (clockAt P V zs) + e * Real.log (stateAt P V zs))) *
                    Real.exp (-Δ) := by ring
              _ = coefAt N V zs * Real.exp (-Δ) := by rw [hcoefExp zs hs]
          rw [hvalue]
          have hbound := long_amp_product_bound hcoeffS (Real.exp_nonneg _)
            (show 0 ≤ (1 : ℝ) by norm_num) hX1
            hdecayOne hBε hX0
          simpa [X, Y, M] using hbound
      | succ j =>
          by_cases hja : N.profiles.clockPower j = 0
          · have hfalse : False := by
              have hdecj : σ * (N.profiles.clockPower j : ℝ) < 0 := by
                simpa [lmRate] using hdec
              rw [hja] at hdecj
              norm_num at hdecj
            exact hfalse.elim
          · let aj : ℝ := (N.profiles.clockPower j : ℝ)
            let bj : ℝ := (N.profiles.statePower j : ℝ)
            have hdecj : σ * aj < 0 := by simpa [lmRate, aj] using hdec
            have hκj : κ ≤ |aj| := by simpa [aj] using hκ j hja
            have hσabs : |σ| = 1 := by
              rcases hσ with hσ | hσ <;> simp [hσ]
            have hprodabs : |σ * aj| = |aj| := by rw [abs_mul, hσabs, one_mul]
            have hσaj : σ * aj = -|aj| := by
              have habs := abs_of_neg hdecj
              rw [hprodabs] at habs
              linarith
            have hscale : Real.exp (aj * (σ * Δ)) ≤ Y := by
              apply Real.exp_le_exp.mpr
              calc
                aj * (σ * Δ) = (σ * aj) * Δ := by ring
                _ = -(|aj| * Δ) := by rw [hσaj]; ring
                _ ≤ -(κ * Δ) := by
                  nlinarith [mul_nonneg (sub_nonneg.mpr hκj) hΔ]
            have hvalue :
                lmVal N.profiles.clockPower e (fun j => (N.profiles.statePower j : ℝ))
                  (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V))
                  l₁ (Real.log (stateAt P V zs)) j.succ =
                  longProfAt N V zs j * Real.exp (aj * (σ * Δ)) := by
              simp only [lmVal, lmCoef, lmRate, lmSexp, Fin.cons_succ, if_neg hja]
              have hp := hprofExp zs hs j
              have harg : aj * l₁ + bj * Real.log (stateAt P V zs) =
                  (aj * Real.log (clockAt P V zs) + bj * Real.log (stateAt P V zs)) +
                    aj * (σ * Δ) := by
                rw [hl₁]
                ring
              rw [harg, Real.exp_add]
              calc
                N.profiles.coefficient j (A.parameter V) *
                    (Real.exp (aj * Real.log (clockAt P V zs) + bj * Real.log (stateAt P V zs)) *
                      Real.exp (aj * (σ * Δ))) =
                    (N.profiles.coefficient j (A.parameter V) *
                      Real.exp (aj * Real.log (clockAt P V zs) + bj * Real.log (stateAt P V zs))) *
                      Real.exp (aj * (σ * Δ)) := by ring
                _ = longProfAt N V zs j * Real.exp (aj * (σ * Δ)) := by rw [← hp]
            rw [hvalue]
            have hcoeff : |longProfAt N V zs j| ≤ B + ε := by linarith [hprofS j]
            have hbound := long_amp_product_bound hcoeff (Real.exp_nonneg _)
              (show 0 ≤ (1 : ℝ) by norm_num) hX1
              hscale hBε hX0
            simpa [X, Y, M] using hbound
    · rw [if_neg hdec]
      have hnonneg : 0 ≤ (B + ε) * X * Y :=
        mul_nonneg (mul_nonneg hBε hX0) hY0
      simpa using hnonneg
  · by_cases hdec : σ * (lmRate N.profiles.clockPower i : ℝ) < 0
    · rw [if_pos hdec]
      have hnonneg : 0 ≤ (B + ε) * X * Y :=
        mul_nonneg (mul_nonneg hBε hX0) hY0
      simpa using hnonneg
    · rw [if_neg hdec]
      cases i using Fin.cases with
      | zero =>
          have hσpos : σ = 1 := by
            rcases hσ with hσ | hσ
            · exact hσ
            · exfalso
              apply hdec
              simp [hσ, lmRate]
          have hvalue :
              lmVal N.profiles.clockPower e (fun j => (N.profiles.statePower j : ℝ))
                (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V))
                l₂ (Real.log (stateAt P V zs)) 0 =
                coefAt N V zf * Real.exp (-Δ) * Real.exp (e * δ) := by
            simp only [lmVal, lmCoef, lmRate, lmSexp, Fin.cons_zero, Rat.cast_one, one_mul]
            have harg : l₂ + e * Real.log (stateAt P V zs) =
                (Real.log (clockAt P V zf) + e * Real.log (stateAt P V zf)) +
                  (-Δ) + e * δ := by
              rw [hl₂, hσpos]
              dsimp [δ]
              ring
            rw [harg, Real.exp_add, Real.exp_add]
            calc
              N.amplitude (A.parameter V) *
                  ((Real.exp (Real.log (clockAt P V zf) + e * Real.log (stateAt P V zf)) *
                    Real.exp (-Δ)) * Real.exp (e * δ)) =
                  (N.amplitude (A.parameter V) *
                    Real.exp (Real.log (clockAt P V zf) + e * Real.log (stateAt P V zf))) *
                    Real.exp (-Δ) * Real.exp (e * δ) := by ring
              _ = coefAt N V zf * Real.exp (-Δ) * Real.exp (e * δ) := by rw [hcoefExp zf hf]
          rw [hvalue]
          have hbound := long_amp_product_bound hcoeffF (Real.exp_nonneg _)
            (Real.exp_nonneg _) hstateE hdecayOne hBε
            hX0
          simpa [X, Y, M] using hbound
      | succ j =>
          by_cases hja : N.profiles.clockPower j = 0
          · simp [lmVal, lmCoef, lmRate, lmSexp, hja]
            have hnonneg : 0 ≤ (B + ε) * X * Y :=
              mul_nonneg (mul_nonneg hBε hX0) hY0
            simpa using hnonneg
          · let aj : ℝ := (N.profiles.clockPower j : ℝ)
            let bj : ℝ := (N.profiles.statePower j : ℝ)
            have hnotj : ¬ σ * aj < 0 := by simpa [lmRate, aj] using hdec
            have hσaj0 : 0 ≤ σ * aj := le_of_not_gt hnotj
            have hκj : κ ≤ |aj| := by simpa [aj] using hκ j hja
            have hσabs : |σ| = 1 := by
              rcases hσ with hσ | hσ <;> simp [hσ]
            have hprodabs : |σ * aj| = |aj| := by rw [abs_mul, hσabs, one_mul]
            have hσaj : σ * aj = |aj| := by
              have habs := abs_of_nonneg hσaj0
              rw [hprodabs] at habs
              exact habs.symm
            have hκprod : κ ≤ σ * aj := by
              calc
                κ ≤ |aj| := hκj
                _ = σ * aj := hσaj.symm
            have hscale : Real.exp (-((σ * aj) * Δ)) ≤ Y := by
              simpa [Y] using long_amp_exp_decay_bound hκprod hΔ
            have hbjM : |bj| ≤ M := by
              have hsum := Finset.single_le_sum
                (f := fun k : Fin N.profiles.count => |(N.profiles.statePower k : ℝ)|)
                (fun k _ => abs_nonneg (N.profiles.statePower k : ℝ)) (Finset.mem_univ j)
              dsimp [bj, M]
              linarith [hsum, abs_nonneg ((N.statePower : ℝ) - 1)]
            have hstatej : Real.exp (bj * δ) ≤ X := by
              simpa [X, M] using long_amp_exp_state_bound hδ hR hbjM
            have hvalue :
                lmVal N.profiles.clockPower e (fun j => (N.profiles.statePower j : ℝ))
                  (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V))
                  l₂ (Real.log (stateAt P V zs)) j.succ =
                  longProfAt N V zf j * Real.exp (-((σ * aj) * Δ)) * Real.exp (bj * δ) := by
              simp only [lmVal, lmCoef, lmRate, lmSexp, Fin.cons_succ, if_neg hja]
              have hp := hprofExp zf hf j
              have harg : aj * l₂ + bj * Real.log (stateAt P V zs) =
                  (aj * Real.log (clockAt P V zf) + bj * Real.log (stateAt P V zf)) +
                    (-((σ * aj) * Δ)) + bj * δ := by
                rw [hl₂]
                dsimp [δ]
                ring
              rw [harg, Real.exp_add, Real.exp_add]
              calc
                N.profiles.coefficient j (A.parameter V) *
                    ((Real.exp (aj * Real.log (clockAt P V zf) + bj * Real.log (stateAt P V zf)) *
                      Real.exp (-((σ * aj) * Δ))) * Real.exp (bj * δ)) =
                    (N.profiles.coefficient j (A.parameter V) *
                      Real.exp (aj * Real.log (clockAt P V zf) + bj * Real.log (stateAt P V zf))) *
                      Real.exp (-((σ * aj) * Δ)) * Real.exp (bj * δ) := by ring
                _ = longProfAt N V zf j * Real.exp (-((σ * aj) * Δ)) * Real.exp (bj * δ) := by
                  rw [← hp]
            rw [hvalue]
            have hcoeff : |longProfAt N V zf j| ≤ B + ε := by linarith [hprofF j]
            have hbound := long_amp_product_bound hcoeff (Real.exp_nonneg _)
              (Real.exp_nonneg _) hstatej hscale hBε
              hX0
            simpa [X, Y, M] using hbound

end Hilbert16.PowerAnnuli
