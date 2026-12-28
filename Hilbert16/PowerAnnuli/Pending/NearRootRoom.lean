import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Realized near-root box arguments lie in the box factor ball

Source: 10-terminal.tex:196-252, 404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/- Proof sketch. Sup norm by blocks (`pi_norm_lt_iff`, `Fin.addCases` three
times, `0 < R`). Ordinary block: `complexify (s₀ • ω) - s₀ • c = s₀ • (complexify ω - c)`
has norm `s₀ ‖complexify ω - c‖ < (R/ρ) ρ = R` (`hreal`). Time-free block:
entries `if nrRate N j = 0 then nrCoef N j p else 0`; when the rate is zero,
`Real.rpow T 0 = 1`, so `hprof x hx j` bounds it by `< R`. Profile block:
`(nearRootProfiles N).value p T 1 j` is `0` or `nrCoef N j p * T ^ rate * 1 ^ 0`,
bounded by `hprof`. State: `|z - 1| ≤ 2ρ₀ < R` by `hstate` (`complexify` of a real,
`Complex.norm_real`). -/
theorem nearRoot_room (N : AnnulusData P ε) {c : ComplexSpace N.factor.ordinaryCount}
    {ρ R ρ₀ : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hreal : ∀ x ∈ P.region,
      ‖complexify (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))) - c‖ < ρ)
    (hprof : ∀ x ∈ P.region ∩ nearRootSet N ρ₀, ∀ j,
      |nrCoef N j (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (P.coordinate x).1 (nrRate N j : ℝ)| < R)
    (hstate : ∀ x ∈ P.region ∩ nearRootSet N ρ₀,
      |(P.coordinate x).2 / (N.amplitude (fun i => x (Fin.castAdd 2 i)) * (P.coordinate x).1) - 1|
        < R) :
    ∀ x ∈ P.region ∩ nearRootSet N ρ₀,
      complexify (Fin.append (Fin.append (nearRootOrdinary N (R / ρ) (fun j => x (Fin.castAdd 2 j)))
        ((nearRootProfiles N).value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1))
        (fun _ : Fin 1 => (P.coordinate x).2 /
          (N.amplitude (fun i => x (Fin.castAdd 2 i)) * (P.coordinate x).1))) ∈
        ball (nearRootCenter N (R / ρ) c) R := by
  intro x hx
  have hxreg : x ∈ P.region := hx.1
  have hroom := hprof x hx
  have hs : 0 < R / ρ := div_pos hR hρ
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  have hOrd : ‖complexify (N.factor.ordinary p) - c‖ < ρ := by
    simpa [p] using hreal x hxreg
  dsimp only [nearRootProfiles]
  rw [mem_ball, dist_eq_norm]
  apply (pi_norm_lt_iff hR).mpr
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro m
    refine Fin.addCases ?_ ?_ m
    · intro m'
      refine Fin.addCases ?_ ?_ m'
      · intro k
        simp only [Pi.sub_apply, complexify, Fin.append_left, Fin.append_right,
          Pi.smul_apply, smul_eq_mul, nearRootCenter, nearRootOrdinary] at ⊢
        have hcoord :
            ↑((R / ρ) * N.factor.ordinary (fun j => x (Fin.castAdd 2 j)) k) -
              ((R / ρ : ℝ) : ℂ) * c k =
            ((R / ρ : ℝ) : ℂ) *
              ((complexify (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))) - c) k) := by
          simp [complexify, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
          ring
        rw [hcoord, norm_mul, Complex.norm_real]
        calc
          |R / ρ| * ‖(complexify (N.factor.ordinary p) - c) k‖ ≤
              |R / ρ| * ‖complexify (N.factor.ordinary p) - c‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm _ k) (abs_nonneg _)
          _ < R := by
            rw [abs_of_pos hs]
            calc
              (R / ρ) * ‖complexify (N.factor.ordinary p) - c‖ <
                  (R / ρ) * ρ := mul_lt_mul_of_pos_left hOrd hs
              _ = R := by rw [div_mul_cancel₀ R (ne_of_gt hρ)]
      · intro j
        simp only [Pi.sub_apply, complexify, Fin.append_left, Fin.append_right,
          nearRootCenter, nearRootOrdinary] at ⊢
        by_cases hz : nrRate N j = 0
        · have hj : |nrCoef N j p| < R := by
            simpa [p, hz, Real.rpow_zero] using hroom j
          simpa [nearRootOrdinary, p, hz, complexify, Complex.norm_real,
            Real.norm_eq_abs] using hj
        · simpa [nearRootOrdinary, p, hz, complexify] using hR
    · intro j
      simp only [Pi.sub_apply, complexify, Fin.append_left, Fin.append_right,
        nearRootCenter] at ⊢
      by_cases hz : nrRate N j = 0
      · simpa [nearRootProfiles, ScalarProfiles.value, p, hz, complexify,
          Complex.norm_real, Real.norm_eq_abs] using hR
      · simpa [nearRootProfiles, ScalarProfiles.value, p, hz, complexify,
          Complex.norm_real, Real.norm_eq_abs] using hroom j
  · intro j
    fin_cases j
    simp only [Pi.sub_apply, complexify, Fin.append_left, Fin.append_right,
      nearRootCenter] at ⊢
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact hstate x hx

end Hilbert16.PowerAnnuli
