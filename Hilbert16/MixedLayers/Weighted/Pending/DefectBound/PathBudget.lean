import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.PathDerivatives
/-! # Polynomial budgets for the input derivatives in a path defect -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Rw : PacketRequest m n k b} {ι : Type}

private theorem exceptional_nonnegative (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

theorem entering_nonnegative (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs
  · exact exceptional_nonnegative P _
  · exact le_rfl

/-- The ordinary inputs and the retained free inputs have a common fixed-power
derivative budget whenever the entering allowance is affine in the current scale. -/
theorem input_derivative_budget (T : ControlledPacketTests F b Rw ι)
    (Ce : ℝ) (hCe : 0 ≤ Ce) :
    ∃ (Nd : ℕ) (Pd : ℝ), 1 ≤ Pd ∧
      ∀ i sign (j : Fin m) z (s Cb : ℝ),
        z ∈ ((T.test i).geometry.room sign j).domain →
        T.threshold.Ready (T.test i).path z.re → 1 ≤ s → 1 ≤ Cb →
        (((T.test i).geometry.determination sign j).scale j z).re = s →
        (T.test i).path.enteringExceptional j ≤ Ce + Ce * s →
        (T.test i).geometry.error.value z.re ≤ 1 / 2 →
        (T.test i).path.referenceLog j z.re ≤ 2 * (s + 1) →
        (∀ l : Fin m, j ≤ l →
          (T.test i).path.referenceLog l z.re ≤ (T.test i).path.referenceLog j z.re) →
        ∀ t : Fin (n + k), (∀ q : Fin k, t = Fin.natAdd n q → j ≤ F.freeNode q) →
          ‖deriv (T.test i).input z t‖ ≤ Pd * (Real.exp (Cb * (s + 1))) ^ Nd := by
  obtain ⟨Kg, hgrowth⟩ := T.ordinary_room_growth
  let Ko : ℝ := max 0 Kg
  let Co : ℝ := Ko * (Ce + 1)
  let Cf : ℝ := 2 * ((T.polylogBound : ℝ) + 2)
  let Pf : ℝ := 2 * T.commonBound * Real.exp (1 / 2)
  let Pd : ℝ := max 1 Pf
  have hM : 0 < T.commonBound := T.commonBound_positive
  have hKo : 0 ≤ Ko := le_max_left _ _
  have hCo : 0 ≤ Co := by dsimp [Co]; positivity
  have hCf : 0 ≤ Cf := by dsimp [Cf]; positivity
  have hPf : 0 ≤ Pf := by dsimp [Pf]; positivity
  have hPd : 1 ≤ Pd := le_max_left _ _
  obtain ⟨Nd, hNd⟩ := exists_nat_ge (max Co Cf)
  have hCoN : Co ≤ (Nd : ℝ) := (le_max_left _ _).trans hNd
  have hCfN : Cf ≤ (Nd : ℝ) := (le_max_right _ _).trans hNd
  refine ⟨Nd, Pd, hPd, ?_⟩
  intro i sign j z s Cb hz hready hs hCb hscale henter herror hLj hgap
  let Ti := T.test i
  let W : ℝ := Real.exp (Cb * (s + 1))
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hW : 0 < W := Real.exp_pos _
  have hPowPd : W ^ Nd ≤ Pd * W ^ Nd := by
    have h := mul_le_mul_of_nonneg_right hPd (pow_nonneg hW.le Nd)
    simpa only [one_mul] using h
  have hexp (a : ℝ) (ha : a ≤ (Nd : ℝ)) : Real.exp (a * (s + 1)) ≤ W ^ Nd := by
    dsimp [W]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hcoef : a ≤ (Nd : ℝ) * Cb :=
      ha.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg Nd) (by linarith : 0 ≤ Cb - 1)])
    nlinarith [mul_le_mul_of_nonneg_right hcoef (by linarith : 0 ≤ s + 1)]
  have hord : z ∈ Ti.ordinary.domain := (Ti.room_ordinary_range hz).1
  have hpath : z ∈ Ti.path.domain := Ti.geometry.path_domain sign j hz
  have hfreeDiff (q : Fin k) :
      DifferentiableAt ℂ (fun w => Complex.exp (Ti.path.freeLog w q)) z :=
    ((analyticAt_pi_iff.mp (Ti.path.freeLog_analytic z hpath)) q).cexp'.differentiableAt
  have hderiv : deriv Ti.input z = Fin.append (deriv Ti.ordinary.value z)
      (fun q => deriv (fun w => Complex.exp (Ti.path.freeLog w q)) z) :=
    (append_hasDerivAt (Ti.ordinary.holomorphic z hord).differentiableAt hfreeDiff).deriv
  have hE0 : 0 ≤ Ti.path.enteringExceptional j := entering_nonnegative Ti.path j
  have hKg : Kg * (s + Ti.path.enteringExceptional j) ≤ Co * (s + 1) := by
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0 Kg) (add_nonneg hs0 hE0)
    have h₂ := mul_le_mul_of_nonneg_left henter hKo
    dsimp [Co]
    nlinarith
  have hlogOrd := hgrowth i sign j z hz
    (lt_of_eq_of_lt (T.test i).geometry_backstep.symm
        ((T.test i).geometry.commonStart_lt_of_mem_room hz)).le hready
  rw [hscale] at hlogOrd
  have hordBound : ‖deriv Ti.ordinary.value z‖ ≤ Real.exp (Co * (s + 1)) := by
    calc
      _ ≤ max 1 ‖deriv Ti.ordinary.value z‖ := le_max_right _ _
      _ = Real.exp (Real.log (max 1 ‖deriv Ti.ordinary.value z‖)) :=
        (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Co * (s + 1)) := Real.exp_le_exp.mpr (hlogOrd.trans hKg)
  intro t
  refine Fin.addCases (fun q => ?_) (fun q => ?_) t
  · intro hslots
    rw [hderiv, Fin.append_left]
    exact (norm_le_pi_norm (deriv Ti.ordinary.value z) q).trans
      (hordBound.trans ((hexp Co hCoN).trans hPowPd))
  · intro hslots
    have hq : j ≤ F.freeNode q := hslots q rfl
    rw [hderiv, Fin.append_right]
    let L := Ti.path.referenceLog j z.re
    have hL : 1 < L := Ti.geometry.reference_positive sign j j z.re hz.1
    have hL0 : 0 ≤ L := zero_le_one.trans hL.le
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL.le
    have hb0 : 0 ≤ 1 + Real.log L := by linarith
    have hbL : 1 + Real.log L ≤ L := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
    have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have hpow : (1 + Real.log L) ^ Ti.geometry.polylogPower ≤
        Real.exp ((T.polylogBound : ℝ) * L) := by
      calc
        _ ≤ L ^ Ti.geometry.polylogPower := pow_le_pow_left₀ hb0 hbL _
        _ ≤ L ^ T.polylogBound := pow_le_pow_right₀ hL.le (T.polylog_bound i)
        _ ≤ Real.exp ((T.polylogBound : ℝ) * L) := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ hL0 hLexp _
    have hraw := retained_free_deriv_le Ti hz q hq herror (hgap (F.freeNode q) hq)
    have h₁ : Real.exp (L + 1 / 2) * (2 * Ti.geometry.constant) ≤
        Real.exp (L + 1 / 2) * (2 * T.commonBound) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (T.geometry_bound i) (by norm_num)) (Real.exp_pos _).le
    have h₂ := mul_le_mul h₁ hLexp hL0
      (by positivity : 0 ≤ Real.exp (L + 1 / 2) * (2 * T.commonBound))
    have h₃ := mul_le_mul h₂ hpow (pow_nonneg hb0 _)
      (by positivity : 0 ≤ Real.exp (L + 1 / 2) * (2 * T.commonBound) * Real.exp L)
    have hid : Real.exp (L + 1 / 2) * (2 * T.commonBound) * Real.exp L *
        Real.exp ((T.polylogBound : ℝ) * L) = Pf * Real.exp (((T.polylogBound : ℝ) + 2) * L) := by
      dsimp [Pf]
      rw [show ((T.polylogBound : ℝ) + 2) * L = L + L + (T.polylogBound : ℝ) * L by ring]
      simp only [Real.exp_add]
      ring
    have hfreeBound : ‖deriv (fun w => Complex.exp (Ti.path.freeLog w q)) z‖ ≤
        Pf * Real.exp (((T.polylogBound : ℝ) + 2) * L) := by
      exact hraw.trans (h₃.trans_eq hid)
    have hLupper : ((T.polylogBound : ℝ) + 2) * L ≤ Cf * (s + 1) := by
      have h := mul_le_mul_of_nonneg_left hLj
        (by positivity : 0 ≤ (T.polylogBound : ℝ) + 2)
      dsimp [Cf]
      nlinarith
    exact hfreeBound.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hLupper) hPf).trans
      (mul_le_mul (le_max_right 1 Pf) (hexp Cf hCfN) (Real.exp_pos _).le
        (zero_le_one.trans hPd)))

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
