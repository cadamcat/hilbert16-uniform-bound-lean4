import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

private theorem addExpSum_abs_exponent_le (L : SlowProfileList) (j : Fin L.count) :
    |(L.exponent j : ℝ)| ≤ addExpSum L := by
  unfold addExpSum
  have h := Finset.single_le_sum
    (f := fun k : Fin L.count => |(L.exponent k : ℝ)| + 1 / |(L.exponent k : ℝ)|)
    (fun k _ => by positivity) (Finset.mem_univ j)
  have hrecip : 0 ≤ 1 / |(L.exponent j : ℝ)| := by positivity
  exact (le_add_of_nonneg_right hrecip).trans h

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

/- Proof sketch. Blocks of the point by `addPoint_blocks`. Points of the branch lie in the piece
(`Fm.supp_sub`): `τ > 0`, `B > 0` (`N.amplitude_positive`), argument in `Fm.dom` (`Fm.phys_dom`)
so `h > 0`, `H₀ ≠ 0`. Then `γ/act = R / (λ H₀ h^λ)` at `tq` (unfold `gammaAt`, `actionAt`;
`H₀/|H₀| / |H₀| = 1/H₀`, `(τ h)^λ = τ^λ h^λ`), so `|δ| ≤ size` by `Fm.phys_ratio`.
`size < amp` from `hamp` (`exp ≥ 1`, `size > 0`). With `x = q/p ∈ (0,1)`:
`0 ≤ x log(1/x) ≤ 1` (`Real.log_le_sub_one_of_pos`), so `|Q/p - 1| = |δ| x log(1/x) ≤ size < 1/2`
(`amp < 1/4` by `AddRoom.amp_small`). Amplitudes (`pi_norm_lt_iff`, `Fin.lastCases`): negative
powers `|yAt tq j| ≤ size` (`Fm.phys_prof`); positive powers
`|yAt tp j| (Q/p)^{e} ≤ size (3/2)^{e} ≤ size exp(|e|) ≤ size exp E` (`Real.rpow_le_rpow`,
`3/2 ≤ exp 1`, `|e_j| ≤ addExpSum`); the last slot is `δ`. Input `|vAt ti| ≤ size`
(`SimpleNonzeroForm.vAt_le`). -/
/-- The damped additive point of an actual passage on the branch with small
readings is admitted, and its outer ratio is close to `1`. -/
theorem addPointAt_mem (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) {σ : ℝ}
    {hσ : σ = -1 ∨ σ = 1} {ω0 : Space N.factor.ordinaryCount}
    {hω0 : ∃ x ∈ Fm.supp,
      ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 2}
    (M : AddRoom (nonzeroAddSpec Fm hlam σ hσ ω0 hω0))
    (V : PolynomialVectorField) (curve : ℝ → Plane) {tq tp ti : ℝ}
    (hq : Fin.append (A.parameter V) (planeCoordinates (curve tq)) ∈ Fm.supp)
    (hp : Fin.append (A.parameter V) (planeCoordinates (curve tp)) ∈ Fm.supp)
    (hi : Fin.append (A.parameter V) (planeCoordinates (curve ti)) ∈ Fm.supp)
    (hlt : Fm.actionAt V curve tq < Fm.actionAt V curve tp)
    (h4 : 4 * Fm.actionAt V curve tq < Fm.outerAt V curve tq tp)
    (hthr : M.thr < Fm.actionAt V curve tq)
    (hamp : 2 * Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ M.amp)
    (hω : ‖N.factor.ordinary (A.parameter V) - ω0‖ < M.pSlack) :
    Fm.addPointAt V curve tq tp ti ∈ M.domain ∧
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
  have hratio : 1 < pv / qv := by
    apply (lt_div_iff₀ hqpos).2
    simpa using hlt'
  have hratio_pos : 0 < pv / qv := div_pos hppos hqpos
  have hE : 0 ≤ E := addExpSum_nonneg _
  have hEexp : 1 ≤ Real.exp E := Real.one_le_exp hE
  have hsizeExp_pos : 0 < Fm.size * Real.exp E := mul_pos Fm.size_positive (Real.exp_pos E)
  have hsizeExp_amp : Fm.size * Real.exp E < M.amp := by
    linarith [hamp]
  have hsize_le_exp : Fm.size ≤ Fm.size * Real.exp E := by
    calc
      Fm.size = Fm.size * 1 := by ring
      _ ≤ Fm.size * Real.exp E := mul_le_mul_of_nonneg_left hEexp Fm.size_positive.le
  have hsize_amp : Fm.size < M.amp := by
    have hdouble : Fm.size * Real.exp E < 2 * (Fm.size * Real.exp E) := by
      nlinarith [hsizeExp_pos]
    have hamp' : 2 * (Fm.size * Real.exp E) ≤ M.amp := by nlinarith [hamp]
    exact hsize_le_exp.trans_lt (hdouble.trans_le hamp')
  have hamp_quarter : M.amp < 1 / 4 := by
    exact lt_of_lt_of_le M.amp_small
      ((min_le_right _ _).trans (min_le_right _ _))
  have hlog_nonneg : 0 ≤ Real.log (pv / qv) := Real.log_nonneg hratio.le
  have hlog_le : Real.log (pv / qv) ≤ pv / qv := by
    calc
      Real.log (pv / qv) ≤ pv / qv - 1 := Real.log_le_sub_one_of_pos hratio_pos
      _ ≤ pv / qv := by linarith
  have hfactor_nonneg : 0 ≤ Real.log (pv / qv) / (pv / qv) :=
    div_nonneg hlog_nonneg hratio_pos.le
  have hfactor_le : Real.log (pv / qv) / (pv / qv) ≤ 1 := by
    exact (div_le_one hratio_pos).2 hlog_le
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
  have hclose : |Qv / pv - 1| < 1 / 2 := by
    have hfactor_abs : |Real.log (pv / qv) / (pv / qv)| ≤ 1 := by
      rw [abs_of_nonneg hfactor_nonneg]
      exact hfactor_le
    calc
      |Qv / pv - 1| = |δv| * |Real.log (pv / qv) / (pv / qv)| := by
        rw [hcloseEq, abs_mul]
      _ ≤ Fm.size * 1 :=
        mul_le_mul hδphys hfactor_abs (abs_nonneg _) Fm.size_positive.le
      _ = Fm.size := by ring
      _ < 1 / 2 := by linarith [hsize_amp, hamp_quarter]
  have hamp_coord : ‖Fm.ampAt V curve tq tp‖ < M.amp := by
    rw [pi_norm_lt_iff M.amp_pos]
    intro j
    rw [Real.norm_eq_abs]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [SimpleNonzeroForm.ampAt, Fin.snoc_last]
      change |δv| < M.amp
      exact lt_of_le_of_lt hδphys hsize_amp
    · simp only [SimpleNonzeroForm.ampAt, Fin.snoc_castSucc]
      split_ifs with he
      · have hy : |Fm.yAt V curve tq j| ≤ Fm.size := by
          have h := Fm.phys_prof _ hq j
          rw [append_castAdd_param] at h
          simpa [SimpleNonzeroForm.yAt, SimpleNonzeroForm.waAt, chartAlong] using h
        calc
          |Fm.yAt V curve tq j| ≤ Fm.size := hy
          _ ≤ Fm.size * Real.exp E := hsize_le_exp
          _ < M.amp := hsizeExp_amp
      · let e : ℝ := ((N.profiles.clockPower j / N.clockPower : ℚ) : ℝ)
        have he_nonneg : 0 ≤ e := by
          dsimp [e]
          exact_mod_cast (le_of_not_gt he)
        have he_abs : |e| ≤ E := by
          simpa [e, E, nonzeroSlow, Fin.snoc_castSucc] using
            addExpSum_abs_exponent_le (nonzeroSlow N hlam) (Fin.castSucc j)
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
          _ < M.amp := hsizeExp_amp
  have hvsize : |Fm.vAt V curve ti| ≤ Fm.size := Fm.vAt_le V curve hi
  have hblocks := addPoint_blocks (s := N.profiles.count + 1)
    (p := N.factor.ordinaryCount) qv Qv δv (Fm.ampAt V curve tq tp)
    (Fm.vAt V curve ti) (N.factor.ordinary (A.parameter V))
  rcases hblocks with ⟨hinner, houter, hdelta, hamp, hinput, hparam⟩
  refine ⟨?_, hclose⟩
  change M.thr < addInner (addPoint qv Qv δv (Fm.ampAt V curve tq tp)
      (Fm.vAt V curve ti) (N.factor.ordinary (A.parameter V))) ∧
    4 * addInner (addPoint qv Qv δv (Fm.ampAt V curve tq tp)
      (Fm.vAt V curve ti) (N.factor.ordinary (A.parameter V))) <
      addOuter (addPoint qv Qv δv (Fm.ampAt V curve tq tp)
        (Fm.vAt V curve ti) (N.factor.ordinary (A.parameter V))) ∧
    |addDelta (addPoint qv Qv δv (Fm.ampAt V curve tq tp)
      (Fm.vAt V curve ti) (N.factor.ordinary (A.parameter V)))| < M.amp ∧
    ‖addAmp (addPoint qv Qv δv (Fm.ampAt V curve tq tp)
      (Fm.vAt V curve ti) (N.factor.ordinary (A.parameter V)))‖ < M.amp ∧
    |addInput (addPoint qv Qv δv (Fm.ampAt V curve tq tp)
      (Fm.vAt V curve ti) (N.factor.ordinary (A.parameter V)))| < M.amp ∧
    ‖addParam (addPoint qv Qv δv (Fm.ampAt V curve tq tp)
      (Fm.vAt V curve ti) (N.factor.ordinary (A.parameter V))) -
        (nonzeroAddSpec Fm hlam σ hσ ω0 hω0).parameterCenter‖ < M.pSlack
  rw [hinner, houter, hdelta, hamp, hinput, hparam]
  have hvsmall : |Fm.vAt V curve ti| < M.amp :=
    lt_of_le_of_lt hvsize hsize_amp
  exact ⟨by simpa [qv] using hthr, by simpa [qv, Qv] using h4,
    by simpa [δv] using lt_of_le_of_lt hδphys hsize_amp,
    hamp_coord, hvsmall, by simpa using hω⟩

end Hilbert16.BoxKernels
