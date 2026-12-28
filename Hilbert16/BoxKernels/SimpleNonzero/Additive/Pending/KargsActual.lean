import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixActual
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/- Proof sketch. Unfold `nzKargs`, `addPointAt`, `outerAt`, `ampAt`, `nzAct`, `nzGam`, `nzY`,
`nzLogSh`, `nzOuter`, `nzAmp`, `actionAt`, `gammaAt`, `yAt`, `vAt`, and use
`zArgLg N C O (log τ) z = zArgAt N C O τ z = boxArg N p (τ, z)` (`zArgAt_eq_lg`, `zArgAt_actual`,
`τ > 0` from `P.positive_clock` via `Fm.supp_sub`). Then: `σ H₀ = |H₀|` (from `σ = ±1` and
`σ H₀ > 0`) and `H₀ / |H₀| = σ`; `exp (c log τ) = τ^c` (`Real.rpow_def_of_pos`);
`τ^c h^c = (τ h)^c` (`Real.mul_rpow`, `h > 0` by `Fm.shift_pos` on `Fm.phys_dom`); and
`log (act_p / act_q) = λ (log τ_p - log τ_q) + λ (log h_p - log h_q)` (`Real.log_div`,
`Real.log_mul`, `Real.log_rpow`, `B > 0` from `N.amplitude_positive`, `H₀` equal at both times by
`SimpleNonzeroForm.base_const`). Componentwise equality of the amplitudes with `Fin.lastCases`. -/
/-- At actual endpoints on the branch with `σ H₀ > 0`, the raw kernel arguments
are the damped additive point of the passage, and the reading of the outer
action is the actual one. -/
theorem nzKargs_actual (Fm : SimpleNonzeroForm N) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    (V : PolynomialVectorField) (curve : ℝ → Plane) {tq tp ti : ℝ}
    (hq : Fin.append (A.parameter V) (planeCoordinates (curve tq)) ∈ Fm.supp)
    (hp : Fin.append (A.parameter V) (planeCoordinates (curve tp)) ∈ Fm.supp)
    (hi : Fin.append (A.parameter V) (planeCoordinates (curve ti)) ∈ Fm.supp)
    (sq : 0 < σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq))) (sp : 0 < σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tp))) :
    nzKargs Fm σ (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V))
        (N.factor.ordinary (A.parameter V))
        (Real.log (chartAlong P V curve tq).1) (chartAlong P V curve tq).2
        (Real.log (chartAlong P V curve tp).1) (chartAlong P V curve tp).2
        (Real.log (chartAlong P V curve ti).1) (chartAlong P V curve ti).2 =
      Fm.addPointAt V curve tq tp ti ∧
    nzAct Fm σ (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V))
        (N.factor.ordinary (A.parameter V))
        (Real.log (chartAlong P V curve tp).1) (chartAlong P V curve tp).2 =
      Fm.actionAt V curve tp := by
  have hqreg := Fm.supp_sub hq
  have hpreg := Fm.supp_sub hp
  have hireg := Fm.supp_sub hi
  have hτq : 0 < (chartAlong P V curve tq).1 := P.positive_clock _ hqreg
  have hτp : 0 < (chartAlong P V curve tp).1 := P.positive_clock _ hpreg
  have hτi : 0 < (chartAlong P V curve ti).1 := P.positive_clock _ hireg
  have hB : 0 < N.amplitude (A.parameter V) := by
    have h := N.amplitude_positive _ hqreg
    rwa [append_castAdd_param] at h
  obtain ⟨K, -, hKd, hK⟩ := Fm.phys_dom
  have hdq := hKd (hK _ hq)
  rw [append_castAdd_param] at hdq
  have hdp := hKd (hK _ hp)
  rw [append_castAdd_param] at hdp
  have hdi := hKd (hK _ hi)
  rw [append_castAdd_param] at hdi
  have hhq : 0 < Fm.shift (boxArg N (A.parameter V) (chartAlong P V curve tq)) :=
    Fm.shift_pos _ hdq
  have hhp : 0 < Fm.shift (boxArg N (A.parameter V) (chartAlong P V curve tp)) :=
    Fm.shift_pos _ hdp
  have hhi : 0 < Fm.shift (boxArg N (A.parameter V) (chartAlong P V curve ti)) :=
    Fm.shift_pos _ hdi
  have harg (s : ℝ) (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp) :
      zArgLg N (fun j => N.profiles.coefficient j (A.parameter V))
          (N.factor.ordinary (A.parameter V)) (Real.log (chartAlong P V curve s).1)
          (chartAlong P V curve s).2 = boxArg N (A.parameter V) (chartAlong P V curve s) := by
    exact (zArgAt_eq_lg _ _ _ _).trans
      (zArgAt_actual _ _ (P.positive_clock _ (Fm.supp_sub hs)))
  have hargq := harg tq hq
  have hargp := harg tp hp
  have hargi := harg ti hi
  have hbaseqp : Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq)) =
      Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tp)) := by
    simpa [SimpleNonzeroForm.waAt] using Fm.base_const V curve tq tp
  have hbase_ne : Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq)) ≠ 0 := by
    intro hz
    rw [hz] at sq
    norm_num at sq
  have hσbase : σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq)) =
      |Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq))| := by
    rcases hσ with hs | hs
    · rw [hs] at sq ⊢
      have hb : Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq)) < 0 := by
        nlinarith
      rw [abs_of_neg hb]
      ring
    · rw [hs] at sq ⊢
      have hb : 0 < Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq)) := by
        nlinarith
      rw [abs_of_pos hb]
      ring
  have hσsq : σ * σ = 1 := by
    rcases hσ with hs | hs <;> rw [hs] <;> norm_num
  have hσne : σ ≠ 0 := by
    rcases hσ with hs | hs <;> rw [hs] <;> norm_num
  have hratio : Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq)) /
      |Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq))| = σ := by
    rw [← hσbase]
    field_simp [hbase_ne, hσne]
    nlinarith [hσsq]
  have hexpq (c : ℝ) : Real.exp (c * Real.log (chartAlong P V curve tq).1) =
      (chartAlong P V curve tq).1 ^ c := by
    calc
      Real.exp (c * Real.log (chartAlong P V curve tq).1) =
          Real.exp (Real.log (chartAlong P V curve tq).1 * c) := by rw [mul_comm]
      _ = _ := (Real.rpow_def_of_pos hτq c).symm
  have hexpp (c : ℝ) : Real.exp (c * Real.log (chartAlong P V curve tp).1) =
      (chartAlong P V curve tp).1 ^ c := by
    calc
      Real.exp (c * Real.log (chartAlong P V curve tp).1) =
          Real.exp (Real.log (chartAlong P V curve tp).1 * c) := by rw [mul_comm]
      _ = _ := (Real.rpow_def_of_pos hτp c).symm
  have hactq : nzAct Fm σ (N.amplitude (A.parameter V))
      (fun j => N.profiles.coefficient j (A.parameter V)) (N.factor.ordinary (A.parameter V))
      (Real.log (chartAlong P V curve tq).1) (chartAlong P V curve tq).2 =
      Fm.actionAt V curve tq := by
    unfold nzAct SimpleNonzeroForm.actionAt
    rw [hargq, hσbase, hexpq (N.clockPower : ℝ), ← Real.mul_rpow hτq.le hhq.le]
  have hactp : nzAct Fm σ (N.amplitude (A.parameter V))
      (fun j => N.profiles.coefficient j (A.parameter V)) (N.factor.ordinary (A.parameter V))
      (Real.log (chartAlong P V curve tp).1) (chartAlong P V curve tp).2 =
      Fm.actionAt V curve tp := by
    unfold nzAct SimpleNonzeroForm.actionAt
    rw [hargp, ← hbaseqp, hσbase, hexpp (N.clockPower : ℝ),
      ← Real.mul_rpow hτp.le hhp.le]
  have hgamq : nzGam Fm σ (N.amplitude (A.parameter V))
      (fun j => N.profiles.coefficient j (A.parameter V)) (N.factor.ordinary (A.parameter V))
      (Real.log (chartAlong P V curve tq).1) (chartAlong P V curve tq).2 =
      Fm.gammaAt V curve tq := by
    unfold nzGam SimpleNonzeroForm.gammaAt
    dsimp
    rw [hargq, hratio, hexpq (N.clockPower : ℝ)]
  have hyq : nzY Fm (fun j => N.profiles.coefficient j (A.parameter V))
      (N.factor.ordinary (A.parameter V)) (Real.log (chartAlong P V curve tq).1)
      (chartAlong P V curve tq).2 = Fm.yAt V curve tq := by
    funext j
    simp only [nzY, SimpleNonzeroForm.yAt, SimpleNonzeroForm.waAt]
    rw [hargq, hexpq ((N.profiles.clockPower j : ℚ) : ℝ),
      Real.mul_rpow hτq.le hhq.le]
    ring
  have hyp : nzY Fm (fun j => N.profiles.coefficient j (A.parameter V))
      (N.factor.ordinary (A.parameter V)) (Real.log (chartAlong P V curve tp).1)
      (chartAlong P V curve tp).2 = Fm.yAt V curve tp := by
    funext j
    simp only [nzY, SimpleNonzeroForm.yAt, SimpleNonzeroForm.waAt]
    rw [hargp, hexpp ((N.profiles.clockPower j : ℚ) : ℝ),
      Real.mul_rpow hτp.le hhp.le]
    ring
  have hactqpos : 0 < Fm.actionAt V curve tq := Fm.actionAt_pos V curve hq
  have hactppos : 0 < Fm.actionAt V curve tp := Fm.actionAt_pos V curve hp
  have hlogq : Real.log (Fm.actionAt V curve tq) =
      Real.log (N.amplitude (A.parameter V)) +
        Real.log |Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq))| +
        (N.clockPower : ℝ) * (Real.log (chartAlong P V curve tq).1 +
          Real.log (Fm.shift (boxArg N (A.parameter V) (chartAlong P V curve tq)))) := by
    unfold SimpleNonzeroForm.actionAt
    rw [Real.log_mul (mul_ne_zero hB.ne' (abs_ne_zero.mpr hbase_ne))
        (Real.rpow_pos_of_pos (mul_pos hτq hhq) _).ne',
      Real.log_mul hB.ne' (abs_ne_zero.mpr hbase_ne),
      Real.log_rpow (mul_pos hτq hhq) _, Real.log_mul hτq.ne' hhq.ne']
  have hlogp : Real.log (Fm.actionAt V curve tp) =
      Real.log (N.amplitude (A.parameter V)) +
        Real.log |Fm.base (boxArg N (A.parameter V) (chartAlong P V curve tq))| +
        (N.clockPower : ℝ) * (Real.log (chartAlong P V curve tp).1 +
          Real.log (Fm.shift (boxArg N (A.parameter V) (chartAlong P V curve tp)))) := by
    unfold SimpleNonzeroForm.actionAt
    rw [← hbaseqp]
    rw [Real.log_mul (mul_ne_zero hB.ne' (abs_ne_zero.mpr hbase_ne))
        (Real.rpow_pos_of_pos (mul_pos hτp hhp) _).ne',
      Real.log_mul hB.ne' (abs_ne_zero.mpr hbase_ne),
      Real.log_rpow (mul_pos hτp hhp) _, Real.log_mul hτp.ne' hhp.ne']
  have hlogratio : Real.log (Fm.actionAt V curve tp / Fm.actionAt V curve tq) =
      (N.clockPower : ℝ) * (Real.log (chartAlong P V curve tp).1 -
        Real.log (chartAlong P V curve tq).1) +
      (N.clockPower : ℝ) *
        (Real.log (Fm.shift (boxArg N (A.parameter V) (chartAlong P V curve tp))) -
          Real.log (Fm.shift (boxArg N (A.parameter V) (chartAlong P V curve tq)))) := by
    rw [Real.log_div hactppos.ne' hactqpos.ne', hlogp, hlogq]
    ring
  have houter : nzOuter Fm σ (N.amplitude (A.parameter V))
      (fun j => N.profiles.coefficient j (A.parameter V)) (N.factor.ordinary (A.parameter V))
      (Real.log (chartAlong P V curve tq).1) (chartAlong P V curve tq).2
      (Real.log (chartAlong P V curve tp).1) (chartAlong P V curve tp).2 =
      Fm.outerAt V curve tq tp := by
    unfold nzOuter nzLogSh SimpleNonzeroForm.outerAt
    rw [hargq, hargp, hactp, hgamq, hlogratio]
  have hamp : nzAmp Fm σ (N.amplitude (A.parameter V))
      (fun j => N.profiles.coefficient j (A.parameter V)) (N.factor.ordinary (A.parameter V))
      (Real.log (chartAlong P V curve tq).1) (chartAlong P V curve tq).2
      (Real.log (chartAlong P V curve tp).1) (chartAlong P V curve tp).2 =
      Fm.ampAt V curve tq tp := by
    funext m
    refine Fin.lastCases ?_ (fun j => ?_) m
    · simp only [nzAmp, SimpleNonzeroForm.ampAt, Fin.snoc_last]
      rw [hgamq, hactq]
    · simp only [nzAmp, SimpleNonzeroForm.ampAt, Fin.snoc_castSucc]
      rw [hyq, hyp, houter, hactp]
  constructor
  · unfold nzKargs SimpleNonzeroForm.addPointAt
    rw [hactq, houter, hgamq, hamp, hargi]
    simp [SimpleNonzeroForm.vAt, SimpleNonzeroForm.waAt]
  · exact hactp

end Hilbert16.BoxKernels
