import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.BiasDomination
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.LogLift
import Hilbert16.Separation.RootNarrowing
/-!
At a point of the pure outer piece where the real part of the biased barrier
is not positive, the determination barrier has real part between half and twice
the real part of a dominating inward bias.
Source: 03-separation.tex:413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- For powers at least two, the inverse logarithm is at most `1 / 256`
once the real part is at least sixteen. -/
private theorem norm_inverseLogPower_of_ge_two {K : ℝ} {L : ℂ}
    (hK : 2 ≤ K) (hL : 16 ≤ L.re) : ‖inverseLogPower K L‖ ≤ 1 / 256 := by
  have hnorm : (16 : ℝ) ≤ ‖L‖ := hL.trans (Complex.re_le_norm L)
  have hlogNonneg : 0 ≤ Real.log ‖L‖ := Real.log_nonneg (by linarith)
  have hlog : Real.log 16 ≤ Real.log ‖L‖ := Real.log_le_log (by norm_num) hnorm
  have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hproduct : 2 * Real.log 16 ≤ K * Real.log ‖L‖ := by nlinarith
  rw [inverseLogPower, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.log_re]
  calc
    _ ≤ Real.exp (-(2 * Real.log 16)) := Real.exp_le_exp.mpr (by linarith [hproduct])
    _ = 1 / 256 := by
      rw [Real.exp_neg]
      have h256 : Real.exp (2 * Real.log 16) = 256 := by
        rw [show (2 : ℝ) * Real.log 16 = Real.log 16 + Real.log 16 by ring,
          Real.exp_add, Real.exp_log (by norm_num)]
        norm_num
      rw [h256]
      norm_num

/-- Margin of the determination barrier at a zero of the biased barrier. -/
theorem detBarrier_re_mem_of_inwardBarrier_re_eq_zero {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) {i : ι} {sign : Bool} {ub : ℝ} {bias : ℂ → ℂ}
    {z : ℂ}
    (hz : z ∈ coupledInterior (A.test i).geometry sign p p)
    (hzd : z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p)
    (hub : ub < z.re)
    (hbiasSector : ‖bias z‖ ≤ 2 * (bias z).re) (hbiasSmall : ‖bias z‖ ≤ 1)
    (hidentity : Complex.exp (inwardBiasedCoupledLogarithm G i ub bias p z) =
      inwardBiasedCoupledRate G i ub bias p z)
    (hlogClose : ‖inwardBiasedCoupledLogarithm G i ub bias p z -
      ((A.test i).geometry.determination sign p).logarithm p z‖ ≤ 1)
    (hlogLower : 16 ≤ (inwardBiasedCoupledLogarithm G i ub bias p z).re)
    (hdetLog : 17 ≤ (((A.test i).geometry.determination sign p).logarithm p z).re)
    (hdominate : nonfinalBiasDomination Q * ((A.test i).geometry.error.value z.re +
        ∑ r ∈ Finset.univ.filter (p ≤ ·),
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖) ≤ (bias z).re)
    (hzero : (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower z).re = 0) :
    (bias z).re / 2 ≤ (((A.test i).geometry.determination sign p).barrier p
        (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z).re ∧
      (((A.test i).geometry.determination sign p).barrier p
        (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z).re ≤
        2 * (bias z).re := by
  -- On the pure outer piece the retained rates are the determination scales.
  -- The logarithm gap is the principal logarithm of their ratio, so the power
  -- term is a small fraction of the bias; domination absorbs the scale errors.
  have _ : ub < z.re := hub
  let geom := (A.test i).geometry
  let B := geom.determination sign p
  let W := geom.sideWeight
  let K := geom.sidePower
  let det := B.barrier p W K z
  let Bhat := inwardBiasedCoupledBarrier G i ub bias W K z
  let cp := correctedFullCoupledRate G i ub p z
  let Zp := B.scale p z
  let L := B.logarithm p z
  let LH := inwardBiasedCoupledLogarithm G i ub bias p z
  let Zh := inwardBiasedCoupledRate G i ub bias p z
  let εLaterSum := ∑ r ∈ Finset.univ.filter (fun t : Fin m => p < t),
    (B.scale r z - correctedFullCoupledRate G i ub r z)
  let P := Zp * inverseLogPower K L - Zh * inverseLogPower K LH
  let ε := ∑ r ∈ Finset.univ.filter (p ≤ ·),
    ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖
  let E := geom.error.value z.re + ε
  let β := (bias z).re
  have horiginal : z ∈ coupledDomain geom sign p :=
    (rootClippedNarrowing geom p).coupled_subset sign hzd
  have hscale (r : Fin m) (hr : p ≤ r) : B.scale r z = fullCoupledRate G i r z :=
    ((fullCoupledRate_eqOn Q i sign r hr horiginal).trans
      ((G.packet i sign).rate_piece p le_rfl r z hr hz horiginal)).symm
  have hcur : Zh = cp - bias z := by
    simp only [Zh, cp, inwardBiasedCoupledRate, ite_true]
  have hK2 : 2 ≤ K := geom.sidePower_lower
  have hK4 : K ≤ 4 := geom.sidePower_upper
  have hW0 : 0 ≤ W := geom.sideWeight_positive.le
  have hWabs : W ≤ |Q.sideWeight| := (Q.side_weight_bound i).trans (le_abs_self _)
  have hβ0 : 0 ≤ β := by linarith [hbiasSector, norm_nonneg (bias z)]
  have hβle : β ≤ 1 := (Complex.re_le_norm (bias z)).trans hbiasSmall
  have hnb : ‖bias z‖ ≤ 2 * β := hbiasSector
  have hE0 : 0 ≤ E := add_nonneg (geom.error.nonnegative z.re)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hε0 : 0 ≤ ε := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hεE : ε ≤ E := le_add_of_nonneg_left (geom.error.nonnegative z.re)
  have hDom : nonfinalBiasDomination Q * E ≤ β := hdominate
  have hDpos : 0 < nonfinalBiasDomination Q := by
    unfold nonfinalBiasDomination
    positivity
  have hDone : (1 : ℝ) ≤ nonfinalBiasDomination Q := by
    simp only [nonfinalBiasDomination]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
    have hs : (1 : ℝ) ≤ |Q.sideWeight| + 1 := by linarith [abs_nonneg Q.sideWeight]
    have hm : (1 : ℝ) ≤ (m + 1 : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m) : 1 ≤ m + 1)
    have h2nn : 0 ≤ (2 : ℝ) ^ 16 := by positivity
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (2 : ℝ) ^ 16 * 1 := mul_le_mul_of_nonneg_right h2 (by norm_num)
      _ ≤ (2 : ℝ) ^ 16 * (|Q.sideWeight| + 1) := mul_le_mul_of_nonneg_left hs h2nn
      _ = (2 : ℝ) ^ 16 * (|Q.sideWeight| + 1) * 1 := by ring
      _ ≤ (2 : ℝ) ^ 16 * (|Q.sideWeight| + 1) * (m + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hm (mul_nonneg h2nn (by linarith [abs_nonneg Q.sideWeight]))
      _ = (2 : ℝ) ^ 16 * (|Q.sideWeight| + 1) * (m + 1) := by norm_cast
  have hEle : E ≤ 1 := by
    have hdiv : E ≤ β / nonfinalBiasDomination Q :=
      (le_div_iff₀ hDpos).mpr (by simpa [mul_comm] using hDom)
    have hfrac : β / nonfinalBiasDomination Q ≤ 1 := by
      rw [div_le_one hDpos]
      exact hβle.trans hDone
    exact hdiv.trans hfrac
  have hmem : p ∈ Finset.univ.filter (p ≤ ·) := by simp [Finset.mem_filter]
  have hδ : ‖cp - Zp‖ ≤ ε := by
    have hZp : Zp = fullCoupledRate G i p z := hscale p le_rfl
    rw [hZp]
    exact Finset.single_le_sum
      (fun r _ => norm_nonneg
        (correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z)) hmem
  have hδ1 : ‖cp - Zp‖ ≤ 1 := hδ.trans (hεE.trans hEle)
  have hZnorm : ‖Zp‖ = Real.exp L.re := by
    have hZp : Zp = Complex.exp L := by
      simp only [Zp, L, BandDetermination.scale]
    rw [hZp, Complex.norm_exp]
  have hZpos : 0 < ‖Zp‖ := by rw [hZnorm]; exact Real.exp_pos _
  have hZge : (18 : ℝ) ≤ ‖Zp‖ := by
    rw [hZnorm]
    linarith [Real.add_one_le_exp L.re, hdetLog]
  have htotal : Zp - Zh = (Zp - cp) + bias z := by rw [hcur]; ring
  have htotal_norm : ‖Zp - Zh‖ ≤ ‖cp - Zp‖ + ‖bias z‖ := by
    rw [htotal, norm_sub_rev]
    exact norm_add_le _ _
  have hbt2 : ‖Zp - Zh‖ ≤ 2 := by linarith [htotal_norm, hδ1, hbiasSmall]
  have hlater (r : Fin m) (hr : r ∈ Finset.univ.filter (fun t : Fin m => p < t)) :
      inwardBiasedCoupledRate G i ub bias r z = correctedFullCoupledRate G i ub r z := by
    have hlt : p < r := (Finset.mem_filter.mp hr).2
    rw [inwardBiasedCoupledRate, ite_eq_right ((ne_of_lt hlt).symm)]
  have hsum : ∑ r ∈ Finset.univ.filter (fun t : Fin m => p < t),
        inwardBiasedCoupledRate G i ub bias r z =
      ∑ r ∈ Finset.univ.filter (fun t : Fin m => p < t),
        correctedFullCoupledRate G i ub r z :=
    Finset.sum_congr rfl hlater
  have hdiv (a L0 : ℂ) : a / Complex.exp ((K : ℂ) * Complex.log L0) =
      a * inverseLogPower K L0 := by
    rw [div_eq_mul_inv, inverseLogPower, ← Complex.exp_neg]
    refine congrArg (fun t => a * Complex.exp t) ?_
    rw [neg_mul]
  have heq : det - Bhat - bias z = (Zp - cp) - (W : ℂ) * εLaterSum - P := by
    dsimp only [det, Bhat, Zp, cp, Zh, L, LH, P, εLaterSum, W, K]
    unfold BandDetermination.barrier inwardBiasedCoupledBarrier
    rw [hsum]
    rw [hdiv (B.scale p z) (B.logarithm p z)]
    rw [hdiv (inwardBiasedCoupledRate G i ub bias p z)
      (inwardBiasedCoupledLogarithm G i ub bias p z)]
    rw [show inwardBiasedCoupledRate G i ub bias p z =
        correctedFullCoupledRate G i ub p z - bias z by
      simp only [inwardBiasedCoupledRate, ite_true]]
    rw [Finset.sum_sub_distrib]
    ring
  have habsIm : |(LH - L).im| ≤ 1 := (Complex.abs_im_le_norm (LH - L)).trans hlogClose
  have himNeg : -Real.pi < (LH - L).im := by
    have hpi : (1 : ℝ) < Real.pi := lt_of_lt_of_le (by norm_num) Real.two_le_pi
    linarith [(abs_le.mp habsIm).1, hpi]
  have himPos : (LH - L).im ≤ Real.pi := by
    have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
    linarith [(abs_le.mp habsIm).2, hpi]
  have hne : Zp ≠ 0 := by simp [Zp, BandDetermination.scale]
  have hqnorm : ‖Zh / Zp - 1‖ = ‖Zp - Zh‖ / ‖Zp‖ := by
    rw [div_sub_one hne, norm_div, norm_sub_rev]
  have hhalf : ‖Zh / Zp - 1‖ ≤ 1 / 2 := by
    rw [hqnorm, div_le_iff₀ hZpos]
    linarith [hbt2, hZge]
  have hlogeq : LH - L = Complex.log (Zh / Zp) := by
    have hZL : Zp = Complex.exp L := by
      simp only [Zp, L, BandDetermination.scale]
    have hexp : Complex.exp (LH - L) = Zh / Zp := by
      rw [Complex.exp_sub, hidentity, hZL]
    rw [← hexp, Complex.log_exp himNeg himPos]
  have hlogBound : ‖LH - L‖ ≤ 2 * ‖Zp - Zh‖ / ‖Zp‖ := by
    calc
      ‖LH - L‖ = ‖Complex.log (Zh / Zp)‖ := by rw [hlogeq]
      _ ≤ 2 * ‖Zh / Zp - 1‖ := norm_log_le_two_mul_norm_sub_one hhalf
      _ = 2 * ‖Zp - Zh‖ / ‖Zp‖ := by rw [hqnorm]; ring
  have hinv : ‖inverseLogPower K L - inverseLogPower K LH‖ ≤ (1 / 64) * ‖LH - L‖ := by
    rw [norm_sub_rev]
    exact norm_inverseLogPower_sub_le (by linarith) hK4 (by linarith) hlogLower
  have hmulLog : ‖LH - L‖ * ‖Zp‖ ≤ 2 * ‖Zp - Zh‖ :=
    (le_div_iff₀ hZpos).mp hlogBound
  have hpiece1 : ‖Zp * (inverseLogPower K L - inverseLogPower K LH)‖ ≤ ‖Zp - Zh‖ / 32 := by
    calc
      ‖Zp * (inverseLogPower K L - inverseLogPower K LH)‖ =
          ‖Zp‖ * ‖inverseLogPower K L - inverseLogPower K LH‖ := by rw [norm_mul]
      _ ≤ ‖Zp‖ * ((1 / 64) * ‖LH - L‖) :=
        mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
      _ = (1 / 64) * (‖LH - L‖ * ‖Zp‖) := by ring
      _ ≤ (1 / 64) * (2 * ‖Zp - Zh‖) := mul_le_mul_of_nonneg_left hmulLog (by norm_num)
      _ = ‖Zp - Zh‖ / 32 := by ring
  have hpiece2 : ‖(Zp - Zh) * inverseLogPower K LH‖ ≤ ‖Zp - Zh‖ / 256 := by
    calc
      ‖(Zp - Zh) * inverseLogPower K LH‖ = ‖Zp - Zh‖ * ‖inverseLogPower K LH‖ := by
        rw [norm_mul]
      _ ≤ ‖Zp - Zh‖ * (1 / 256) := mul_le_mul_of_nonneg_left
        (norm_inverseLogPower_of_ge_two hK2 hlogLower) (norm_nonneg _)
      _ = ‖Zp - Zh‖ / 256 := by ring
  have hPeq : P = Zp * (inverseLogPower K L - inverseLogPower K LH) +
      (Zp - Zh) * inverseLogPower K LH := by
    ring
  have hPnorm : ‖P‖ ≤ (9 / 256) * ‖Zp - Zh‖ := by
    rw [hPeq]
    calc
      _ ≤ ‖Zp * (inverseLogPower K L - inverseLogPower K LH)‖ +
          ‖(Zp - Zh) * inverseLogPower K LH‖ := norm_add_le _ _
      _ ≤ ‖Zp - Zh‖ / 32 + ‖Zp - Zh‖ / 256 := add_le_add hpiece1 hpiece2
      _ = (9 / 256) * ‖Zp - Zh‖ := by ring
  have hsub : Finset.univ.filter (fun t : Fin m => p < t) ⊆ Finset.univ.filter (p ≤ ·) := by
    intro r hr
    have h := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨h.1, h.2.le⟩
  have hεlater : ∑ r ∈ Finset.univ.filter (fun t : Fin m => p < t),
      ‖B.scale r z - correctedFullCoupledRate G i ub r z‖ ≤ ε := by
    refine (Finset.sum_congr rfl ?_).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _)
    intro r hr
    rw [hscale r (Finset.mem_filter.mp hr).2.le, norm_sub_rev]
  have hweighted : ‖(W : ℂ) * εLaterSum‖ ≤ W * ∑ r ∈ Finset.univ.filter (fun t : Fin m => p < t),
      ‖B.scale r z - correctedFullCoupledRate G i ub r z‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hW0]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW0
  have hthree : ‖(Zp - cp) - (W : ℂ) * εLaterSum - P‖ ≤
      ‖Zp - cp‖ + ‖(W : ℂ) * εLaterSum‖ + ‖P‖ := by
    calc
      _ ≤ ‖(Zp - cp) - (W : ℂ) * εLaterSum‖ + ‖P‖ := norm_sub_le _ _
      _ ≤ ‖Zp - cp‖ + ‖(W : ℂ) * εLaterSum‖ + ‖P‖ :=
        add_le_add (norm_sub_le _ _) (le_rfl : ‖P‖ ≤ ‖P‖)
  have hnorm_err : ‖det - Bhat - bias z‖ ≤ β / 8 := by
    rw [heq]
    have hPβ : (9 / 256) * ‖Zp - Zh‖ ≤ (9 / 256) * ‖cp - Zp‖ + (9 / 128) * β := by
      have hsplit : (9 / 256) * ‖Zp - Zh‖ ≤ (9 / 256) * (‖cp - Zp‖ + ‖bias z‖) :=
        mul_le_mul_of_nonneg_left htotal_norm (by norm_num)
      have hbias : (9 / 256) * ‖bias z‖ ≤ (9 / 128) * β := by
        have hmul : (9 / 256) * ‖bias z‖ ≤ (9 / 256) * (2 * β) :=
          mul_le_mul_of_nonneg_left hnb (by norm_num)
        linarith
      have hdistrib : (9 / 256) * (‖cp - Zp‖ + ‖bias z‖) =
          (9 / 256) * ‖cp - Zp‖ + (9 / 256) * ‖bias z‖ := by ring
      linarith
    have hroom : (|Q.sideWeight| + 2) * E ≤ β / (2 : ℝ) ^ 15 := by
      have hpow : (2 : ℝ) ^ 16 = (2 : ℝ) ^ 15 * 2 := by
        rw [show (16 : ℕ) = 15 + 1 by norm_num, pow_succ]
      have hsum : |Q.sideWeight| + 2 ≤ 2 * (|Q.sideWeight| + 1) := by linarith
      have hm : (1 : ℝ) ≤ (m + 1 : ℝ) := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m) : 1 ≤ m + 1)
      have h15 : 0 ≤ (2 : ℝ) ^ 15 := by positivity
      have hcoeff : (|Q.sideWeight| + 2) * (2 : ℝ) ^ 15 ≤ nonfinalBiasDomination Q := by
        simp only [nonfinalBiasDomination]
        calc
          (|Q.sideWeight| + 2) * (2 : ℝ) ^ 15 ≤
              (2 * (|Q.sideWeight| + 1)) * (2 : ℝ) ^ 15 :=
            mul_le_mul_of_nonneg_right hsum h15
          _ = (2 : ℝ) ^ 16 * (|Q.sideWeight| + 1) := by rw [hpow]; ring
          _ = (2 : ℝ) ^ 16 * (|Q.sideWeight| + 1) * 1 := by ring
          _ ≤ (2 : ℝ) ^ 16 * (|Q.sideWeight| + 1) * (m + 1 : ℝ) :=
            mul_le_mul_of_nonneg_left hm
              (mul_nonneg (by positivity) (by linarith [abs_nonneg Q.sideWeight]))
          _ = (2 : ℝ) ^ 16 * (|Q.sideWeight| + 1) * (m + 1) := by norm_cast
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 15)]
      calc
        (|Q.sideWeight| + 2) * E * (2 : ℝ) ^ 15 =
            (|Q.sideWeight| + 2) * (2 : ℝ) ^ 15 * E := by ring
        _ ≤ nonfinalBiasDomination Q * E := mul_le_mul_of_nonneg_right hcoeff hE0
        _ ≤ β := hDom
    have hnum : (1 + |Q.sideWeight| + 9 / 256) * E + (9 / 128) * β ≤ β / 8 := by
      have hloose : (1 + |Q.sideWeight| + 9 / 256) ≤ |Q.sideWeight| + 2 := by linarith
      have hEcoef : (1 + |Q.sideWeight| + 9 / 256) * E ≤ (7 / 128) * β := by
        have hstep : (1 + |Q.sideWeight| + 9 / 256) * E ≤ (|Q.sideWeight| + 2) * E :=
          mul_le_mul_of_nonneg_right hloose hE0
        have hfrac : β / (2 : ℝ) ^ 15 ≤ (7 / 128) * β := by
          have hc : (1 / (2 : ℝ) ^ 15) ≤ 7 / 128 := by norm_num
          have hrewrite : β / (2 : ℝ) ^ 15 = (1 / (2 : ℝ) ^ 15) * β := by ring
          rw [hrewrite]
          exact mul_le_mul_of_nonneg_right hc hβ0
        exact hstep.trans (hroom.trans hfrac)
      calc
        (1 + |Q.sideWeight| + 9 / 256) * E + (9 / 128) * β ≤
            (7 / 128) * β + (9 / 128) * β :=
          add_le_add hEcoef (le_rfl : (9 / 128) * β ≤ (9 / 128) * β)
        _ = β / 8 := by ring
    calc
      ‖(Zp - cp) - (W : ℂ) * εLaterSum - P‖ ≤
          ‖Zp - cp‖ + ‖(W : ℂ) * εLaterSum‖ + ‖P‖ := hthree
      _ ≤ ‖Zp - cp‖ + W * ∑ r ∈ Finset.univ.filter (fun t : Fin m => p < t),
            ‖B.scale r z - correctedFullCoupledRate G i ub r z‖ +
          (9 / 256) * ‖Zp - Zh‖ :=
        add_le_add (add_le_add le_rfl hweighted) hPnorm
      _ ≤ (1 + |Q.sideWeight|) * ε + (9 / 256) * ‖cp - Zp‖ + (9 / 128) * β := by
        have hrev : ‖Zp - cp‖ + W * ∑ r ∈ Finset.univ.filter (fun t : Fin m => p < t),
            ‖B.scale r z - correctedFullCoupledRate G i ub r z‖ ≤
            (1 + |Q.sideWeight|) * ε := by
          calc
            _ ≤ ‖cp - Zp‖ + |Q.sideWeight| * ε := by
              rw [norm_sub_rev]
              exact add_le_add le_rfl (mul_le_mul hWabs hεlater
                (Finset.sum_nonneg fun _ _ => norm_nonneg _) (abs_nonneg _))
            _ ≤ ε + |Q.sideWeight| * ε := by gcongr
            _ = (1 + |Q.sideWeight|) * ε := by ring
        linarith [hPβ]
      _ ≤ (1 + |Q.sideWeight| + 9 / 256) * ε + (9 / 128) * β := by
        have hrest : (9 / 256) * ‖cp - Zp‖ ≤ (9 / 256) * ε :=
          mul_le_mul_of_nonneg_left hδ (by norm_num)
        have hform : (1 + |Q.sideWeight|) * ε + (9 / 256) * ‖cp - Zp‖ ≤
            (1 + |Q.sideWeight| + 9 / 256) * ε := by linarith
        linarith
      _ ≤ (1 + |Q.sideWeight| + 9 / 256) * E + (9 / 128) * β :=
        add_le_add (mul_le_mul_of_nonneg_left hεE (by linarith [abs_nonneg Q.sideWeight])) le_rfl
      _ ≤ β / 8 := hnum
  have hclose : |det.re - β| ≤ β / 8 := by
    have hre : (det - Bhat - bias z).re = det.re - β := by
      have hB : Bhat.re = 0 := hzero
      simp only [Complex.sub_re, hB, β]
      ring
    rw [← hre]
    exact (Complex.abs_re_le_norm _).trans hnorm_err
  have hlow : β / 2 ≤ det.re := by linarith [(abs_le.mp hclose).1, hβ0]
  have hhigh : det.re ≤ 2 * β := by linarith [(abs_le.mp hclose).2, hβ0]
  exact ⟨hlow, hhigh⟩

end Hilbert16.Separation
