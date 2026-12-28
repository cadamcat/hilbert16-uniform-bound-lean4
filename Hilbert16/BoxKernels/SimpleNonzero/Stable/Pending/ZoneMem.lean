import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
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
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Family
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

/- Proof sketch (template: `addPointAt_mem`, SimpleNonzero/Additive/Pending/PointMem.lean). Write
`q, p` for the actions at `tq, tp` (positive, `actionAt_pos`), `γ = gammaAt tq`, `Q = outerAt tq tp`,
`E = addExpSum (nonzeroSlow N hlam)`, `R = Fm.radius`. From `hsize` and `stAmpOf_le`:
`size * exp (2E) ≤ min 1 (R/2) / 128`, so `size ≤ 1/128` and `size * exp E * exp E ≤ R/256`.
`|γ/q| ≤ size` exactly as in `addPointAt_mem` (`Fm.phys_ratio` at `tq`). Ordinary block:
`N.factor.ordinary (A.parameter V) ∈ physOrdA Fm` (the point of `tq`, `append_castAdd_param`), hence in
its closure (`subset_closure`). `Q/p = 1 + (γ/q)·(q/p)·log(p/q)` and `0 ≤ x log(1/x) ≤ 1` for
`x = q/p ∈ (0,1)` give `|Q/p - 1| ≤ size ≤ 1/2`; so the amplitudes (`pi_norm_le_iff_of_nonneg`,
`Fin.lastCases`) are bounded by `size * (3/2)^{|e|} ≤ size * exp E` (`Fm.phys_prof` at `tq` or `tp`,
`|e_j| ≤ E` by `nzExp_abs_le`), and the last one is `|γ/q| ≤ size`; hence
`‖ampAt‖ ≤ size * exp E ≤ R / (4 exp E)`. `|γ/q| ≤ 1/32`. Finally `Q - q = (p - q) + γ log(p/q) ≥
(p - q)(1 - |γ|/q) ≥ 0` (`Real.log_le_sub_one_of_pos`) and `Q ≤ 4q`, so `(Q - q)/q ∈ [0, 3]`. -/
/-- The parameter tuple of a bounded-ratio passage of a branch with small form lies in the zone. -/
theorem stTuple_zone (κ : Elimination.StableRoomData → ℝ) (Fm : SimpleNonzeroForm N)
    (hlam : N.clockPower ≠ 0) (V : PolynomialVectorField) (curve : ℝ → Plane) {tq tp : ℝ}
    (hq : Fin.append (A.parameter V) (planeCoordinates (curve tq)) ∈ Fm.supp)
    (hp : Fin.append (A.parameter V) (planeCoordinates (curve tp)) ∈ Fm.supp)
    (hlt : Fm.actionAt V curve tq < Fm.actionAt V curve tp)
    (h4 : Fm.outerAt V curve tq tp ≤ 4 * Fm.actionAt V curve tq)
    (hsize : 2 * Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) ≤ stAmpOf κ Fm) :
    (N.factor.ordinary (A.parameter V), Fm.ampAt V curve tq tp,
      Fm.gammaAt V curve tq / Fm.actionAt V curve tq,
      (Fm.outerAt V curve tq tp - Fm.actionAt V curve tq) / Fm.actionAt V curve tq) ∈
      stZone Fm hlam ∧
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
  have hEexp : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2Eexp : 1 ≤ Real.exp (2 * E) :=
    Real.one_le_exp (mul_nonneg (by norm_num) hE)
  have hexp2 : Real.exp (2 * E) = Real.exp E * Real.exp E := by
    rw [show (2 : ℝ) * E = E + E by ring, Real.exp_add]
  have hx : 2 * (Fm.size * Real.exp (2 * E)) ≤ min 1 (Fm.radius / 2) / 64 := by
    simpa [mul_assoc] using hsize.trans (stAmpOf_le κ Fm)
  have hsize_exp : Fm.size * Real.exp (2 * E) ≤ min 1 (Fm.radius / 2) / 128 := by
    rw [mul_comm] at hx
    have hdiv : Fm.size * Real.exp (2 * E) ≤ (min 1 (Fm.radius / 2) / 64) / 2 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 hx
    exact hdiv.trans_eq (by ring)
  have hsize_le_exp2 : Fm.size ≤ Fm.size * Real.exp (2 * E) := by
    nth_rw 1 [← mul_one Fm.size]
    exact mul_le_mul_of_nonneg_left h2Eexp Fm.size_positive.le
  have hsize128 : Fm.size ≤ 1 / 128 := by
    calc
      Fm.size ≤ Fm.size * Real.exp (2 * E) := hsize_le_exp2
      _ ≤ min 1 (Fm.radius / 2) / 128 := hsize_exp
      _ ≤ (1 : ℝ) / 128 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hsizeR : Fm.size * Real.exp (2 * E) ≤ Fm.radius / 256 := by
    calc
      Fm.size * Real.exp (2 * E) ≤ min 1 (Fm.radius / 2) / 128 := hsize_exp
      _ ≤ (Fm.radius / 2) / 128 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ = Fm.radius / 256 := by ring
  have hsize_le_exp : Fm.size ≤ Fm.size * Real.exp E := by
    nth_rw 1 [← mul_one Fm.size]
    exact mul_le_mul_of_nonneg_left hEexp Fm.size_positive.le
  have hamp_le : Fm.size * Real.exp E ≤
      Fm.radius / (4 * Real.exp E) := by
    have hexp : 0 < Real.exp E := Real.exp_pos _
    have hmul : Fm.size * Real.exp E * Real.exp E ≤ Fm.radius / 256 := by
      calc
        Fm.size * Real.exp E * Real.exp E = Fm.size * (Real.exp E * Real.exp E) := by ring
        _ = Fm.size * Real.exp (2 * E) := by rw [← hexp2]
        _ ≤ Fm.radius / 256 := hsizeR
    have hdiv : Fm.size * Real.exp E ≤ (Fm.radius / 256) / Real.exp E :=
      (le_div_iff₀ hexp).2 hmul
    calc
      Fm.size * Real.exp E ≤ (Fm.radius / 256) / Real.exp E := hdiv
      _ = Fm.radius / (256 * Real.exp E) := by rw [div_div]
      _ ≤ Fm.radius / (4 * Real.exp E) := by
        refine div_le_div_of_nonneg_left Fm.radius_positive.le
          (mul_pos (by norm_num) hexp) ?_
        exact mul_le_mul_of_nonneg_right (by norm_num) hexp.le
  have hlog_nonneg : 0 ≤ Real.log (pv / qv) := Real.log_nonneg hratio.le
  have hlog_le_sub : Real.log (pv / qv) ≤ pv / qv - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  have hlog_le : Real.log (pv / qv) ≤ pv / qv := by
    calc
      Real.log (pv / qv) ≤ pv / qv - 1 := hlog_le_sub
      _ ≤ pv / qv := by linarith
  have hfactor_nonneg : 0 ≤ Real.log (pv / qv) / (pv / qv) :=
    div_nonneg hlog_nonneg hratio_pos.le
  have hfactor_le : Real.log (pv / qv) / (pv / qv) ≤ 1 :=
    (div_le_one hratio_pos).2 hlog_le
  have hQdef : Qv = pv + gv * Real.log (pv / qv) := rfl
  have hδdef : δv = gv / qv := rfl
  have hcloseEq : Qv / pv - 1 = δv * (Real.log (pv / qv) / (pv / qv)) := by
    rw [hQdef, hδdef]
    field_simp [hppos.ne', hqpos.ne']
    ring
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
    hclose_le.trans_lt (lt_of_le_of_lt hsize128 (by norm_num))
  have hQdiff : Qv - qv = (pv - qv) + gv * Real.log (pv / qv) := by
    simp only [Qv, SimpleNonzeroForm.outerAt]
    ring
  have hδabs : |gv| / qv = |δv| := by
    dsimp [δv]
    rw [abs_div, abs_of_pos hqpos]
  have hδ1 : |δv| ≤ 1 := by
    calc
      |δv| ≤ Fm.size := hδphys
      _ ≤ 1 / 128 := hsize128
      _ ≤ 1 := by norm_num
  have hQmq : 0 ≤ Qv - qv := by
    rw [hQdiff]
    have h1 : -|gv| * Real.log (pv / qv) ≤ gv * Real.log (pv / qv) :=
      mul_le_mul_of_nonneg_right (neg_abs_le gv) hlog_nonneg
    have hsub : (pv - qv) / qv = pv / qv - 1 := by field_simp [hqpos.ne']
    have h2 : Real.log (pv / qv) ≤ (pv - qv) / qv := by
      rw [hsub]
      exact hlog_le_sub
    have h3 : -|gv| * ((pv - qv) / qv) ≤ -|gv| * Real.log (pv / qv) :=
      mul_le_mul_of_nonpos_left h2 (neg_nonpos.mpr (abs_nonneg gv))
    have h4 : (pv - qv) * (1 - |gv| / qv) =
        (pv - qv) + -|gv| * ((pv - qv) / qv) := by
      field_simp [hqpos.ne']
      ring
    have h5 : 0 ≤ (pv - qv) * (1 - |δv|) :=
      mul_nonneg (sub_nonneg.mpr hlt'.le) (by linarith [hδ1])
    calc
      0 ≤ (pv - qv) * (1 - |δv|) := h5
      _ = (pv - qv) * (1 - |gv| / qv) := by rw [hδabs]
      _ = (pv - qv) + -|gv| * ((pv - qv) / qv) := h4
      _ ≤ (pv - qv) + -|gv| * Real.log (pv / qv) := by linarith [h3]
      _ ≤ (pv - qv) + gv * Real.log (pv / qv) := by linarith [h1]
  have hMmem : (Qv - qv) / qv ∈ Icc (0 : ℝ) 3 := by
    rw [mem_Icc]
    refine ⟨div_nonneg hQmq hqpos.le, ?_⟩
    rw [div_le_iff₀ hqpos]
    have h4' : Qv ≤ 4 * qv := by simpa [Qv, qv] using h4
    linarith
  have hδIcc : δv ∈ Icc (-(1 / 32)) (1 / 32) := by
    rw [mem_Icc, ← abs_le]
    calc
      |δv| ≤ Fm.size := hδphys
      _ ≤ 1 / 128 := hsize128
      _ ≤ 1 / 32 := by norm_num
  have hord : N.factor.ordinary (A.parameter V) ∈ closure (physOrdA Fm) := by
    refine subset_closure ?_
    refine ⟨Fin.append (A.parameter V) (planeCoordinates (curve tq)), hq, ?_⟩
    rw [append_castAdd_param]
  have hball_le : ‖Fm.ampAt V curve tq tp‖ ≤ Fm.radius / (4 * Real.exp E) := by
    rw [pi_norm_le_iff_of_nonneg (div_nonneg Fm.radius_positive.le (by positivity))]
    intro j
    rw [Real.norm_eq_abs]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [SimpleNonzeroForm.ampAt, Fin.snoc_last]
      change |δv| ≤ Fm.radius / (4 * Real.exp E)
      calc
        |δv| ≤ Fm.size := hδphys
        _ ≤ Fm.size * Real.exp E := hsize_le_exp
        _ ≤ Fm.radius / (4 * Real.exp E) := hamp_le
    · simp only [SimpleNonzeroForm.ampAt, Fin.snoc_castSucc]
      split_ifs with he
      · have hy : |Fm.yAt V curve tq j| ≤ Fm.size := by
          have h := Fm.phys_prof _ hq j
          rw [append_castAdd_param] at h
          simpa [SimpleNonzeroForm.yAt, SimpleNonzeroForm.waAt, chartAlong] using h
        calc
          |Fm.yAt V curve tq j| ≤ Fm.size := hy
          _ ≤ Fm.size * Real.exp E := hsize_le_exp
          _ ≤ Fm.radius / (4 * Real.exp E) := hamp_le
      · let e : ℝ := ((N.profiles.clockPower j / N.clockPower : ℚ) : ℝ)
        have he_nonneg : 0 ≤ e := by
          dsimp [e]
          exact_mod_cast (le_of_not_gt he)
        have he_abs : |e| ≤ E := by
          simpa [e, E, nzExp, nonzeroSlow, Fin.snoc_castSucc] using
            nzExp_abs_le (N := N) hlam (Fin.castSucc j)
        have he_le : e ≤ E := (le_abs_self e).trans he_abs
        have hratio_upper : Qv / pv ≤ 3 / 2 := by
          have h := (abs_lt.mp hclose).2
          linarith
        have hQratio_pos : 0 < Qv / pv := by
          have h := (abs_lt.mp hclose).1
          linarith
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
          _ ≤ Fm.radius / (4 * Real.exp E) := hamp_le
  have hball : Fm.ampAt V curve tq tp ∈
      Metric.closedBall 0 (Fm.radius / (4 * Real.exp (addExpSum (nonzeroSlow N hlam)))) := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    simpa [E] using hball_le
  constructor
  · rw [stZone, mem_prod]
    refine ⟨hord, ?_⟩
    rw [mem_prod]
    refine ⟨hball, ?_⟩
    rw [mem_prod]
    exact ⟨by simpa [δv, gv, qv] using hδIcc, by simpa [Qv, qv] using hMmem⟩
  · simpa [Qv, pv] using hclose

end Hilbert16.BoxKernels
