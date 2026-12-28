import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/- Proof sketch. Points of the branch lie in the piece (`Fm.supp_sub`), so `τ > 0`
(`P.positive_clock`), `B > 0` (`N.amplitude_positive`, with `append_castAdd_param`), and the
argument lies in `Fm.dom` (`Fm.phys_dom`), so `h > 0` (`Fm.shift_pos`) and `H₀ ≠ 0`
(`Fm.base_ne`); `H₀` is the same at both times (`SimpleNonzeroForm.base_const`). With
`X_u = τ_u h_u > 0`: `actionAt s / actionAt t = (X_s / X_t)^λ` (`Real.div_rpow`,
`B |H₀|` cancels), and `((X_s/X_t)^λ)^{r/λ} = (X_s/X_t)^r` (`Real.rpow_mul` for a nonnegative
base, `λ * (r / λ) = r` as `λ ≠ 0`; push the ℚ cast). Finally
`b_j X_s^r = b_j X_t^r (X_s/X_t)^r` (`Real.div_rpow`, `X_t^r ≠ 0`). -/
/-- The realized profiles at two times of a branch differ by the power
`r_j / λ` of the action ratio. -/
theorem SimpleNonzeroForm.yAt_ratio (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (V : PolynomialVectorField) (curve : ℝ → Plane) {s t : ℝ}
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp)
    (ht : Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ Fm.supp)
    (j : Fin N.profiles.count) :
    Fm.yAt V curve s j = Fm.yAt V curve t j *
      (Fm.actionAt V curve s / Fm.actionAt V curve t) ^
        (((N.profiles.clockPower j / N.clockPower : ℚ)) : ℝ) := by
  let p := A.parameter V
  let τs := (chartAlong P V curve s).1
  let τt := (chartAlong P V curve t).1
  let ws := boxArg N p (chartAlong P V curve s)
  let wt := boxArg N p (chartAlong P V curve t)
  let Xs := τs * Fm.shift ws
  let Xt := τt * Fm.shift wt
  let lamR : ℝ := N.clockPower
  let r : ℝ := N.profiles.clockPower j
  let B := N.amplitude p
  have hsRegion : Fin.append p (planeCoordinates (curve s)) ∈ P.region :=
    Fm.supp_sub hs
  have htRegion : Fin.append p (planeCoordinates (curve t)) ∈ P.region :=
    Fm.supp_sub ht
  have hτs : 0 < τs := by
    exact P.positive_clock _ hsRegion
  have hτt : 0 < τt := by
    exact P.positive_clock _ htRegion
  obtain ⟨K, -, hKdom, hK⟩ := Fm.phys_dom
  have hws : ws ∈ Fm.dom := by
    apply hKdom
    have h := hK _ hs
    simpa [ws, p, chartAlong, append_castAdd_param] using h
  have hwt : wt ∈ Fm.dom := by
    apply hKdom
    have h := hK _ ht
    simpa [wt, p, chartAlong, append_castAdd_param] using h
  have hhs : 0 < Fm.shift ws := Fm.shift_pos _ hws
  have hht : 0 < Fm.shift wt := Fm.shift_pos _ hwt
  have hXs : 0 < Xs := mul_pos hτs hhs
  have hXt : 0 < Xt := mul_pos hτt hht
  have hBs : 0 < B := by
    have h := N.amplitude_positive _ hsRegion
    simpa [p, append_castAdd_param] using h
  have hbase : Fm.base ws = Fm.base wt := by
    exact Fm.base_const V curve s t
  have hbase_ne : Fm.base ws ≠ 0 := Fm.base_ne _ hws
  have hbase_ne_t : Fm.base wt ≠ 0 := by
    rw [← hbase]
    exact hbase_ne
  have hratio : Fm.actionAt V curve s / Fm.actionAt V curve t = (Xs / Xt) ^ lamR := by
    have hAs : Fm.actionAt V curve s = B * |Fm.base ws| * Xs ^ lamR := by
      rfl
    have hAt : Fm.actionAt V curve t = B * |Fm.base wt| * Xt ^ lamR := by
      rfl
    rw [hAs, hAt, hbase, Real.div_rpow hXs.le hXt.le]
    have hfac : B * |Fm.base wt| ≠ 0 := mul_ne_zero hBs.ne' (abs_ne_zero.mpr hbase_ne_t)
    field_simp [hfac, abs_ne_zero.mpr hbase_ne_t]
  have hmul : lamR * (((N.profiles.clockPower j / N.clockPower : ℚ) : ℝ)) = r := by
    have hq : N.clockPower * (N.profiles.clockPower j / N.clockPower) =
        N.profiles.clockPower j := mul_div_cancel₀ _ hlam
    change (N.clockPower : ℝ) *
      ((N.profiles.clockPower j / N.clockPower : ℚ) : ℝ) =
        (N.profiles.clockPower j : ℝ)
    exact_mod_cast hq
  have hratio_pow :
      (Fm.actionAt V curve s / Fm.actionAt V curve t) ^
        (((N.profiles.clockPower j / N.clockPower : ℚ)) : ℝ) = (Xs / Xt) ^ r := by
    rw [hratio, ← Real.rpow_mul (div_nonneg hXs.le hXt.le) lamR
      (((N.profiles.clockPower j / N.clockPower : ℚ)) : ℝ), hmul]
  have hys : Fm.yAt V curve s j = N.profiles.coefficient j p * Xs ^ r := by
    rfl
  have hyt : Fm.yAt V curve t j = N.profiles.coefficient j p * Xt ^ r := by
    rfl
  calc
    Fm.yAt V curve s j = N.profiles.coefficient j p * Xs ^ r := hys
    _ = (N.profiles.coefficient j p * Xt ^ r) * (Xs / Xt) ^ r := by
      rw [Real.div_rpow hXs.le hXt.le]
      field_simp [(Real.rpow_pos_of_pos hXt r).ne']
    _ = Fm.yAt V curve t j *
        (Fm.actionAt V curve s / Fm.actionAt V curve t) ^
          (((N.profiles.clockPower j / N.clockPower : ℚ)) : ℝ) := by
      rw [hyt, ← hratio_pow]

end Hilbert16.BoxKernels
