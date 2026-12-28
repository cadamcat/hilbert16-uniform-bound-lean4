import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Family
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Path
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

private theorem three_halves_rpow_le_exp {u E : ℝ} (hu : 0 ≤ u) (huE : u ≤ E) :
    (3 / 2 : ℝ) ^ u ≤ Real.exp E := by
  have hlog : Real.log (3 / 2 : ℝ) ≤ 1 := by
    calc
      Real.log (3 / 2 : ℝ) ≤ 3 / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      _ ≤ 1 := by norm_num
  have hmul : Real.log (3 / 2 : ℝ) * u ≤ E := by
    calc
      Real.log (3 / 2 : ℝ) * u ≤ 1 * u := mul_le_mul_of_nonneg_right hlog hu
      _ = u := by ring
      _ ≤ E := huE
  rw [Real.rpow_def_of_pos (by norm_num : 0 < (3 / 2 : ℝ)) u]
  exact Real.exp_le_exp.mpr hmul

private theorem gamma_action_ratio {B τ H h R c : ℝ}
    (hB : B ≠ 0) (hτ : 0 < τ) (hH : H ≠ 0) (hh : 0 < h) (hc : c ≠ 0) :
    ((H / |H|) * B * τ ^ c * R / c) / (B * |H| * (τ * h) ^ c) =
      R / (c * H * h ^ c) := by
  rw [Real.mul_rpow hτ.le hh.le]
  rcases lt_trichotomy H 0 with hneg | heq | hpos
  · rw [abs_of_neg hneg]
    field_simp [hB, hneg.ne', hc, (Real.rpow_pos_of_pos hτ c).ne',
      (Real.rpow_pos_of_pos hh c).ne']
  · exact (hH heq).elim
  · rw [abs_of_pos hpos]
    field_simp [hB, hpos.ne', hc, (Real.rpow_pos_of_pos hτ c).ne',
      (Real.rpow_pos_of_pos hh c).ne']

/- Proof sketch (template: `stTuple_zone`, Stable/Pending/ZoneMem.lean, and `addPointAt_mem`). With
`E = addExpSum (nonzeroSlow N hlam)`: from `hsize`, `size ≤ 1/600`, `size * exp (2E) ≤ R/600`.
`|γ/q| ≤ size` (`Fm.phys_ratio` at `tq`); `|Q/p - 1| ≤ size` (`x log (1/x) ∈ [0,1]`); amplitudes:
negative powers `|yAt tq j| ≤ size` (`Fm.phys_prof`), positive powers
`|yAt tp j| (Q/p)^e ≤ size (3/2)^{|e|} ≤ size exp E` (`nzExp_abs_le`), last slot `|γ/q| ≤ size`;
so `‖ampAt‖ ≤ size exp E` (`pi_norm_le_iff_of_nonneg`). The ordinary block is in `physOrdA Fm`
(point of `tq`, `append_castAdd_param`), hence in its closure. `(Q - q)/q ∈ [0, 3]` from
`Q - q = (p - q) + γ log (p/q) ≥ 0` and `Q ≤ 4q`. -/
/-- The parameter tuple of a bounded-ratio passage of a branch lies in the zone of
small amplitudes. -/
theorem ordTuple_zone (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (V : PolynomialVectorField) (curve : ℝ → Plane) {tq tp : ℝ}
    (hq : Fin.append (A.parameter V) (planeCoordinates (curve tq)) ∈ Fm.supp)
    (hp : Fin.append (A.parameter V) (planeCoordinates (curve tp)) ∈ Fm.supp)
    (hlt : Fm.actionAt V curve tq < Fm.actionAt V curve tp)
    (h4 : Fm.outerAt V curve tq tp ≤ 4 * Fm.actionAt V curve tq)
    (hsize : 600 * Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) *
      (1 + Fm.remA.bound / Fm.radius) ≤ min 1 Fm.radius) :
    N.factor.ordinary (A.parameter V) ∈ closure (physOrdA Fm) ∧
      ‖Fm.ampAt V curve tq tp‖ ≤ Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)) ∧
      |Fm.gammaAt V curve tq / Fm.actionAt V curve tq| ≤ Fm.size ∧
      (Fm.outerAt V curve tq tp - Fm.actionAt V curve tq) / Fm.actionAt V curve tq ∈
        Icc (0 : ℝ) 3 ∧
      |Fm.outerAt V curve tq tp / Fm.actionAt V curve tp - 1| < 1 / 2 := by
  let qv := Fm.actionAt V curve tq
  let pv := Fm.actionAt V curve tp
  let gv := Fm.gammaAt V curve tq
  let Qv := Fm.outerAt V curve tq tp
  let δv := gv / qv
  let E := addExpSum (nonzeroSlow N hlam)
  let wq := boxArg N (A.parameter V) (chartAlong P V curve tq)
  have hqpos : 0 < qv := by
    dsimp [qv]
    exact Fm.actionAt_pos V curve hq
  have hppos : 0 < pv := by
    dsimp [pv]
    exact Fm.actionAt_pos V curve hp
  have hlt' : qv < pv := by simpa [qv, pv] using hlt
  have hratio : 1 < pv / qv := (lt_div_iff₀ hqpos).2 (by simpa using hlt')
  have hratio_pos : 0 < pv / qv := div_pos hppos hqpos
  have hE : 0 ≤ E := addExpSum_nonneg _
  have hExp1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have hsize_le_exp : Fm.size ≤ Fm.size * Real.exp E := by
    calc
      Fm.size = Fm.size * 1 := by ring
      _ ≤ Fm.size * Real.exp E := mul_le_mul_of_nonneg_left hExp1 Fm.size_positive.le
  have hsize_le : Fm.size ≤ 1 / 600 := by
    have hb := Fm.remA.bound_positive
    have hR := Fm.radius_positive
    have hE2 : 1 ≤ Real.exp (2 * E) :=
      Real.one_le_exp (by linarith [hE])
    have hfac : 1 ≤ 1 + Fm.remA.bound / Fm.radius := by
      have : 0 ≤ Fm.remA.bound / Fm.radius := by positivity
      linarith
    have hsz := Fm.size_positive
    have : 600 * Fm.size ≤ 1 := by
      calc
        600 * Fm.size ≤ 600 * Fm.size * Real.exp (2 * E) *
            (1 + Fm.remA.bound / Fm.radius) := by
          have : 600 * Fm.size ≤ 600 * Fm.size * Real.exp (2 * E) := by nlinarith
          nlinarith
        _ ≤ min 1 Fm.radius := by simpa [E] using hsize
        _ ≤ 1 := min_le_left _ _
    linarith
  have hlog_nonneg : 0 ≤ Real.log (pv / qv) := Real.log_nonneg hratio.le
  have hlog_le : Real.log (pv / qv) ≤ pv / qv := by
    calc
      Real.log (pv / qv) ≤ pv / qv - 1 := Real.log_le_sub_one_of_pos hratio_pos
      _ ≤ pv / qv := by linarith
  have hfactor_nonneg : 0 ≤ Real.log (pv / qv) / (pv / qv) :=
    div_nonneg hlog_nonneg hratio_pos.le
  have hfactor_le : Real.log (pv / qv) / (pv / qv) ≤ 1 :=
    (div_le_one₀ hratio_pos).2 hlog_le
  have hQdef : Qv = pv + gv * Real.log (pv / qv) := rfl
  have hδdef : δv = gv / qv := rfl
  have hcloseEq : Qv / pv - 1 = δv * (Real.log (pv / qv) / (pv / qv)) := by
    rw [hQdef, hδdef]
    field_simp [hppos.ne', hqpos.ne']
    <;> ring
  have hregq : Fin.append (A.parameter V) (planeCoordinates (curve tq)) ∈ P.region :=
    Fm.supp_sub hq
  have hB : 0 < N.amplitude (A.parameter V) := by
    have h := N.amplitude_positive _ hregq
    rwa [append_castAdd_param] at h
  have hτ : 0 < (chartAlong P V curve tq).1 := P.positive_clock _ hregq
  have hdomq : wq ∈ Fm.dom := by
    obtain ⟨K, -, hKdom, hKphys⟩ := Fm.phys_dom
    have hK := hKphys _ hq
    rw [append_castAdd_param] at hK
    exact hKdom hK
  have hshift : 0 < Fm.shift wq := Fm.shift_pos wq hdomq
  have hbase : Fm.base wq ≠ 0 := Fm.base_ne wq hdomq
  have hγratio : gv / qv =
      Fm.rest wq / (N.clockPower * Fm.base wq * Fm.shift wq ^ (N.clockPower : ℝ)) := by
    dsimp [gv, qv, SimpleNonzeroForm.gammaAt, SimpleNonzeroForm.actionAt, wq]
    have hclockReal : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hlam
    change ((Fm.base wq / |Fm.base wq|) * N.amplitude (A.parameter V) *
        (chartAlong P V curve tq).1 ^ (N.clockPower : ℝ) * Fm.rest wq /
          (N.clockPower : ℝ)) /
        (N.amplitude (A.parameter V) * |Fm.base wq| *
          ((chartAlong P V curve tq).1 * Fm.shift wq) ^ (N.clockPower : ℝ)) =
      Fm.rest wq / ((N.clockPower : ℝ) * Fm.base wq * Fm.shift wq ^ (N.clockPower : ℝ))
    exact gamma_action_ratio hB.ne' hτ hbase hshift hclockReal
  have hδphys : |δv| ≤ Fm.size := by
    have h := Fm.phys_ratio _ hq
    rw [append_castAdd_param] at h
    rw [hδdef, hγratio]
    exact h
  have hgv_le : |gv| / qv ≤ Fm.size := by
    calc
      |gv| / qv = |gv / qv| := by rw [abs_div, abs_of_pos hqpos]
      _ = |δv| := by rw [hδdef]
      _ ≤ Fm.size := hδphys
  have hclose_le : |Qv / pv - 1| ≤ Fm.size := by
    have hfactor_abs : |Real.log (pv / qv) / (pv / qv)| ≤ 1 := by
      rw [abs_of_nonneg hfactor_nonneg]
      exact hfactor_le
    calc
      |Qv / pv - 1| = |δv| * |Real.log (pv / qv) / (pv / qv)| := by
        rw [hcloseEq, abs_mul]
      _ ≤ Fm.size * 1 :=
        mul_le_mul hδphys hfactor_abs (abs_nonneg _) Fm.size_positive.le
      _ = Fm.size := by ring
  have hclose : |Qv / pv - 1| < 1 / 2 :=
    lt_of_le_of_lt (hclose_le.trans hsize_le) (by norm_num)
  have hQratio_pos : 0 < Qv / pv := by
    have h := (abs_le.mp hclose_le).1
    linarith [h, hsize_le]
  have hratio_upper : Qv / pv ≤ 3 / 2 := by
    have h := (abs_le.mp hclose_le).2
    linarith [h, hsize_le]
  have hamp_coord : ‖Fm.ampAt V curve tq tp‖ ≤ Fm.size * Real.exp E := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg Fm.size_positive.le (Real.exp_pos E).le)]
    intro j
    rw [Real.norm_eq_abs]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [SimpleNonzeroForm.ampAt, Fin.snoc_last]
      change |δv| ≤ Fm.size * Real.exp E
      exact hδphys.trans hsize_le_exp
    · simp only [SimpleNonzeroForm.ampAt, Fin.snoc_castSucc]
      split_ifs with he
      · have hy : |Fm.yAt V curve tq j| ≤ Fm.size := by
          have h := Fm.phys_prof _ hq j
          rw [append_castAdd_param] at h
          simpa [SimpleNonzeroForm.yAt, SimpleNonzeroForm.waAt, chartAlong] using h
        calc
          |Fm.yAt V curve tq j| ≤ Fm.size := hy
          _ ≤ Fm.size * Real.exp E := hsize_le_exp
      · let e : ℝ := ((N.profiles.clockPower j / N.clockPower : ℚ) : ℝ)
        have he_nonneg : 0 ≤ e := by
          dsimp [e]
          exact_mod_cast (le_of_not_gt he)
        have he_abs : |e| ≤ E := by
          simpa [e, E, nzExp, nonzeroSlow, Fin.snoc_castSucc] using
            nzExp_abs_le hlam (Fin.castSucc j)
        have he_le : e ≤ E := (le_abs_self e).trans he_abs
        have hpow : (Qv / pv) ^ e ≤ Real.exp E := by
          calc
            (Qv / pv) ^ e ≤ (3 / 2 : ℝ) ^ e :=
              Real.rpow_le_rpow hQratio_pos.le hratio_upper he_nonneg
            _ ≤ Real.exp E := three_halves_rpow_le_exp he_nonneg he_le
        have hy : |Fm.yAt V curve tp j| ≤ Fm.size := by
          have h := Fm.phys_prof _ hp j
          rw [append_castAdd_param] at h
          simpa [SimpleNonzeroForm.yAt, SimpleNonzeroForm.waAt, chartAlong] using h
        calc
          |Fm.yAt V curve tp j * (Qv / pv) ^ e| =
              |Fm.yAt V curve tp j| * (Qv / pv) ^ e := by
                rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hQratio_pos.le _)]
          _ ≤ Fm.size * (Qv / pv) ^ e :=
              mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hQratio_pos.le _)
          _ ≤ Fm.size * Real.exp E :=
              mul_le_mul_of_nonneg_left hpow Fm.size_positive.le
  have hlog_div : Real.log (pv / qv) ≤ (pv - qv) / qv := by
    have hsub : pv / qv - 1 = (pv - qv) / qv := by field_simp [hqpos.ne']
    linarith [Real.log_le_sub_one_of_pos hratio_pos]
  have hcross : -(|gv| / qv) * (pv - qv) ≤ gv * Real.log (pv / qv) := by
    have h1 : -|gv| * Real.log (pv / qv) ≤ gv * Real.log (pv / qv) :=
      mul_le_mul_of_nonneg_right (neg_abs_le gv) hlog_nonneg
    have h2 : -|gv| * ((pv - qv) / qv) ≤ -|gv| * Real.log (pv / qv) :=
      mul_le_mul_of_nonpos_left hlog_div (by linarith [abs_nonneg gv])
    have h3 : -|gv| * ((pv - qv) / qv) = -(|gv| / qv) * (pv - qv) := by
      field_simp [hqpos.ne']
    linarith
  have hQge : 0 ≤ Qv - qv := by
    have hsub : Qv - qv = (pv - qv) + gv * Real.log (pv / qv) := by rw [hQdef]; ring
    have hfac : 0 ≤ 1 - |gv| / qv := by linarith [hgv_le, hsize_le]
    have hdiff : 0 ≤ pv - qv := by linarith
    have hprod : 0 ≤ (pv - qv) * (1 - |gv| / qv) := mul_nonneg hdiff hfac
    have hrew : (pv - qv) * (1 - |gv| / qv) =
        (pv - qv) - (|gv| / qv) * (pv - qv) := by ring
    linarith
  have hspan : (Qv - qv) / qv ∈ Icc (0 : ℝ) 3 := by
    refine ⟨div_nonneg hQge hqpos.le, ?_⟩
    rw [div_le_iff₀ hqpos]
    linarith [show Qv ≤ 4 * qv by simpa [Qv, qv] using h4]
  have hmem : N.factor.ordinary (A.parameter V) ∈ closure (physOrdA Fm) :=
    subset_closure ⟨Fin.append (A.parameter V) (planeCoordinates (curve tq)), hq, by
      rw [append_castAdd_param]⟩
  refine ⟨hmem, ?_, ?_, hspan, ?_⟩
  · simpa [E] using hamp_coord
  · simpa [δv, gv, qv] using hδphys
  · simpa [Qv, pv] using hclose

end Hilbert16.BoxKernels
