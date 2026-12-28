import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Endpoint
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Pending.RoomState
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.DampedMixed.Barrier
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.ScalarExistence
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ScalarSubdivision
  Hilbert16.TerminalAnnuli MeasureTheory Set
open scoped NNReal

private theorem additiveOuterEnd_bounds {q Q δ : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hδ : |δ| < 1 / 4) :
    q < outerEnd q Q δ ∧ action q δ (outerEnd q Q δ) = Q ∧
      3 * outerEnd q Q δ ≤ 4 * Q := by
  have hQ : 0 < Q := hq.trans hqQ
  have hratio : 0 < (2 * Q) / q := div_pos (by linarith) hq
  have hlog := Real.log_le_sub_one_of_pos hratio
  have hlog0 : 0 ≤ Real.log ((2 * Q) / q) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hq]
    linarith
  have hδlo := (abs_lt.mp hδ).1
  have hmul : -(1 / 4 : ℝ) * q * Real.log ((2 * Q) / q) ≤
      δ * q * Real.log ((2 * Q) / q) := by
    calc -(1 / 4 : ℝ) * q * Real.log ((2 * Q) / q) =
          -(1 / 4 : ℝ) * (q * Real.log ((2 * Q) / q)) := by ring
      _ ≤ δ * (q * Real.log ((2 * Q) / q)) :=
        mul_le_mul_of_nonneg_right hδlo.le (mul_nonneg hq.le hlog0)
      _ = δ * q * Real.log ((2 * Q) / q) := by ring
  have hqlog : q * Real.log ((2 * Q) / q) ≤ 2 * Q - q := by
    have h := mul_le_mul_of_nonneg_left hlog hq.le
    have heq : q * ((2 * Q) / q - 1) = 2 * Q - q := by field_simp
    rw [heq] at h
    linarith
  have hright : Q < action q δ (2 * Q) := by
    have haction : action q δ (2 * Q) = 2 * Q + δ * q * Real.log ((2 * Q) / q) := by
      simp [action, mul_assoc]
    rw [haction]
    nlinarith
  have hleft : action q δ q < Q := by
    have haction : action q δ q = q := by simp [action, hq.ne']
    rw [haction]
    exact hqQ
  have hle : q ≤ 2 * Q := by linarith
  have hcont : ContinuousOn (action q δ) (Icc q (2 * Q)) := by
    have hdiv : ContinuousOn (fun w : ℝ => w / q) (Icc q (2 * Q)) :=
      continuousOn_id.div_const q
    have hlog : ContinuousOn (fun w : ℝ => Real.log (w / q)) (Icc q (2 * Q)) :=
      Real.continuousOn_log.comp hdiv fun w hw =>
        (div_pos (hq.trans_le hw.1) hq).ne'
    have hfun : (action q δ) = fun w : ℝ => w + (δ * q) * Real.log (w / q) := by
      funext w
      simp [action, mul_assoc]
    rw [hfun]
    exact continuousOn_id.add (continuousOn_const.mul hlog)
  obtain ⟨p, hp, hact⟩ := intermediate_value_Icc hle hcont ⟨hleft.le, hright.le⟩
  have hpq : q < p := by
    by_contra! hnot
    have heq : p = q := le_antisymm hnot hp.1
    rw [heq] at hact
    have : action q δ q = q := by simp [action, hq.ne']
    rw [this] at hact
    linarith
  let hroot : ∃ r : ℝ, q < r ∧ action q δ r = Q := ⟨p, hpq, hact⟩
  have hout : outerEnd q Q δ = Classical.choose hroot := by
    simp [outerEnd, hroot]
  have hchosen := Classical.choose_spec hroot
  have hp' : q < outerEnd q Q δ := by rw [hout]; exact hchosen.1
  have hact' : action q δ (outerEnd q Q δ) = Q := by rw [hout]; exact hchosen.2
  have hlogp0 : 0 ≤ Real.log (outerEnd q Q δ / q) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hq]
    linarith
  have hlogp := Real.log_le_sub_one_of_pos (div_pos (lt_trans hq hp') hq)
  have hqlogp : q * Real.log (outerEnd q Q δ / q) ≤ outerEnd q Q δ - q := by
    have h := mul_le_mul_of_nonneg_left hlogp hq.le
    have heq : q * (outerEnd q Q δ / q - 1) = outerEnd q Q δ - q := by field_simp
    rw [heq] at h
    linarith
  have hδp : -(1 / 4 : ℝ) * q * Real.log (outerEnd q Q δ / q) ≤
      δ * q * Real.log (outerEnd q Q δ / q) := by
    calc -(1 / 4 : ℝ) * q * Real.log (outerEnd q Q δ / q) =
          -(1 / 4 : ℝ) * (q * Real.log (outerEnd q Q δ / q)) := by ring
      _ ≤ δ * (q * Real.log (outerEnd q Q δ / q)) :=
        mul_le_mul_of_nonneg_right hδlo.le (mul_nonneg hq.le hlogp0)
      _ = δ * q * Real.log (outerEnd q Q δ / q) := by ring
  have hbound : 3 * outerEnd q Q δ ≤ 4 * Q := by
    have hform : Q = outerEnd q Q δ + δ * q * Real.log (outerEnd q Q δ / q) := by
      simpa [action, mul_assoc] using hact'.symm
    nlinarith
  exact ⟨hp', hact', hbound⟩

private theorem additiveSlowProfiles_norm_lt {S : AdditiveASpec} (M : AddRoom S)
    {x : APoint S} (hx : x ∈ M.domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)‖ <
      S.profileRadius / 2 ∧ ∀ j : Fin S.slow.count,
        0 < Real.rpow (if S.slow.exponent j < 0 then addW S x t / addInner x
          else addW S x t / addOuter x) (S.slow.exponent j : ℝ) ∧
        Real.rpow (if S.slow.exponent j < 0 then addW S x t / addInner x
          else addW S x t / addOuter x) (S.slow.exponent j : ℝ) ≤ Real.exp (addExpSum S.slow) := by
  obtain ⟨hthr, hqQ, hδ, hχ, _, _⟩ := hx
  let q := addInner x
  let Q := addOuter x
  let δ := addDelta x
  let p := addEnd S x
  let L := p - q
  have hq : 0 < q := by dsimp [q]; linarith [M.thr_large, hthr]
  have hqQ' : q < Q := by nlinarith [hq, hqQ]
  have hQ : 0 < Q := hq.trans hqQ'
  have hamp14 : M.amp < 1 / 4 := by
    have h := M.amp_le_min
    have hmin : min (min 1 S.profileRadius) S.stateRadius ≤ 1 :=
      (min_le_left _ _).trans (min_le_left _ _)
    calc M.amp ≤ min (min 1 S.profileRadius) S.stateRadius / 16 := h
      _ ≤ 1 / 16 := div_le_div_of_nonneg_right hmin (by norm_num)
      _ < 1 / 4 := by norm_num
  have hend := additiveOuterEnd_bounds hq hqQ' (hδ.trans hamp14)
  have hpq : q < p := by simpa [p, q, addEnd] using hend.1
  have hpQ : 3 * p ≤ 4 * Q := by simpa [p, Q, addEnd] using hend.2.2
  have hL : 0 < L := by dsimp [L]; linarith
  have hw : q ≤ addW S x t ∧ addW S x t ≤ p := by
    by_cases hneg : S.sign = -1
    · rw [addW, if_pos hneg]
      constructor
      · change q ≤ q + t * L
        nlinarith [mul_nonneg ht.1 hL.le]
      · change q + t * L ≤ p
        nlinarith [mul_le_mul_of_nonneg_left ht.2 hL.le]
    · have hpos : S.sign = 1 := by
        rcases S.sign_choice with h | h
        · exact (hneg h).elim
        · exact h
      rw [addW, if_neg hneg]
      constructor
      · change q ≤ p - t * L
        nlinarith [mul_le_mul_of_nonneg_right ht.2 hL.le]
      · change p - t * L ≤ p
        nlinarith [mul_nonneg ht.1 hL.le]
  have hE : 0 ≤ addExpSum S.slow := addExpSum_nonneg _
  have hmin : 0 < min (min 1 S.profileRadius) S.stateRadius :=
    lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive
  have hminRp : min (min 1 S.profileRadius) S.stateRadius ≤ S.profileRadius :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hbudget : addBudget (additiveARoomData S) * Real.exp (addExpSum S.slow) ≤ 1 / 16 := by
    unfold addBudget
    have hfactor : 1 ≤ 1 +
        |(additiveARoomData S).boundRatio| * addExpSum (additiveARoomData S).slow := by
      have hE' := addExpSum_nonneg (additiveARoomData S).slow
      have hmul := mul_nonneg (abs_nonneg (additiveARoomData S).boundRatio) hE'
      linarith
    rw [show addExpSum (additiveARoomData S).slow = addExpSum S.slow by rfl]
    have hcancel :
        (1 / (16 * Real.exp (addExpSum S.slow) *
          (1 + |(additiveARoomData S).boundRatio| * addExpSum S.slow))) *
          Real.exp (addExpSum S.slow) =
        1 / (16 * (1 + |(additiveARoomData S).boundRatio| * addExpSum S.slow)) := by
      field_simp [ne_of_gt (Real.exp_pos (addExpSum S.slow))]
    rw [hcancel]
    apply one_div_le_one_div_of_le (by norm_num)
    simp only [additiveARoomData] at hfactor ⊢
    nlinarith [hfactor]
  have hampExp : M.amp * Real.exp (addExpSum S.slow) ≤
      min (min 1 S.profileRadius) S.stateRadius / 16 := by
    calc M.amp * Real.exp (addExpSum S.slow)
        ≤ (addBudget (additiveARoomData S) *
            min (min 1 S.profileRadius) S.stateRadius) * Real.exp (addExpSum S.slow) :=
          mul_le_mul_of_nonneg_right M.amp_le (Real.exp_pos _).le
      _ = min (min 1 S.profileRadius) S.stateRadius *
            (addBudget (additiveARoomData S) * Real.exp (addExpSum S.slow)) := by ring
      _ ≤ min (min 1 S.profileRadius) S.stateRadius * (1 / 16) :=
          mul_le_mul_of_nonneg_left hbudget hmin.le
      _ = _ := by ring
  have hexp1 : (4 / 3 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
    linarith
  have hfactor : ∀ j : Fin S.slow.count,
      0 < Real.rpow (if S.slow.exponent j < 0 then addW S x t / q
        else addW S x t / Q) (S.slow.exponent j : ℝ) ∧
      Real.rpow (if S.slow.exponent j < 0 then addW S x t / q
        else addW S x t / Q) (S.slow.exponent j : ℝ) ≤ Real.exp (addExpSum S.slow) := by
    intro j
    let e : ℝ := (S.slow.exponent j : ℝ)
    have he0 : e ≠ 0 := by
      dsimp [e]
      exact_mod_cast S.slow.nonzero j
    have hweight : |e| ≤ addExpSum S.slow := by
      unfold addExpSum
      have hterm : |(S.slow.exponent j : ℝ)| +
          1 / |(S.slow.exponent j : ℝ)| ≤
          ∑ k : Fin S.slow.count,
            (|(S.slow.exponent k : ℝ)| + 1 / |(S.slow.exponent k : ℝ)|) :=
        Finset.single_le_sum
          (f := fun k : Fin S.slow.count =>
            |(S.slow.exponent k : ℝ)| + 1 / |(S.slow.exponent k : ℝ)|)
          (fun k _ => by positivity) (Finset.mem_univ j)
      calc |e| ≤ |e| + 1 / |e| := by
            have hrec : 0 ≤ (1 : ℝ) / |e| := div_nonneg (by norm_num) (abs_nonneg e)
            linarith
        _ = |(S.slow.exponent j : ℝ)| +
            1 / |(S.slow.exponent j : ℝ)| := by rfl
        _ ≤ ∑ k : Fin S.slow.count,
            (|(S.slow.exponent k : ℝ)| + 1 / |(S.slow.exponent k : ℝ)|) := hterm
    by_cases hen : S.slow.exponent j < 0
    · have he : e < 0 := by dsimp [e]; exact_mod_cast hen
      have hb : 1 ≤ addW S x t / q := (le_div_iff₀ hq).2 (by simpa using hw.1)
      have hp := Real.rpow_le_one_of_one_le_of_nonpos hb he.le
      constructor
      · simpa only [if_pos hen, e, Real.rpow_eq_pow] using
          (Real.rpow_pos_of_pos (div_pos (lt_of_lt_of_le hq hw.1) hq) e)
      · calc Real.rpow (if S.slow.exponent j < 0 then addW S x t / q else addW S x t / Q) e
              ≤ 1 := by simpa only [if_pos hen, e, Real.rpow_eq_pow] using hp
          _ ≤ Real.exp (addExpSum S.slow) := Real.one_le_exp hE
    · have he : 0 < e := by
        have hne : S.slow.exponent j ≠ 0 := S.slow.nonzero j
        have hnot : ¬ e < 0 := by
          intro hh
          exact hen (by dsimp [e] at hh; exact_mod_cast hh)
        have hnonzero : e ≠ 0 := he0
        exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hnonzero)
      have hbase : addW S x t / Q ≤ 4 / 3 := by
        calc addW S x t / Q ≤ p / Q := div_le_div_of_nonneg_right hw.2 hQ.le
          _ ≤ 4 / 3 := (div_le_iff₀ hQ).2 (by nlinarith [hpQ])
      have hpow1 := Real.rpow_le_rpow (div_nonneg (by linarith [hq, hw.1]) hQ.le)
        hbase he.le
      have hpow2 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4 / 3) hexp1 he.le
      have hpowexp : Real.rpow (Real.exp 1) e ≤ Real.exp e := by
        rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]
        simp
      constructor
      · simpa only [if_neg hen, e, Real.rpow_eq_pow] using
          (Real.rpow_pos_of_pos (div_pos (lt_of_lt_of_le hq hw.1) hQ) e)
      · calc Real.rpow (if S.slow.exponent j < 0 then addW S x t / q else addW S x t / Q) e
              ≤ Real.rpow (Real.exp 1) e := by
                simpa only [if_neg hen, Real.rpow_eq_pow] using hpow1.trans hpow2
          _ ≤ Real.exp e := hpowexp
          _ ≤ Real.exp (addExpSum S.slow) :=
            Real.exp_le_exp.mpr (le_trans (le_abs_self e) hweight)
  have hnorm :
      ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)‖ ≤
        ‖addAmp x‖ * Real.exp (addExpSum S.slow) := by
    have hnonneg : 0 ≤ ‖addAmp x‖ * Real.exp (addExpSum S.slow) := by positivity
    apply (pi_norm_le_iff_of_nonneg hnonneg).2
    intro j
    obtain ⟨hpos, hfactor'⟩ := hfactor j
    have hχj : |addAmp x j| ≤ ‖addAmp x‖ := norm_le_pi_norm (addAmp x) j
    calc ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x) j‖
        = |addAmp x j| * Real.rpow
            (if S.slow.exponent j < 0 then addW S x t / q else addW S x t / Q)
            (S.slow.exponent j : ℝ) := by
              simp only [slowProfiles, Real.norm_eq_abs, abs_mul]
              have hpos' : 0 < Real.rpow
                  (if S.slow.exponent j < 0 then addW S x t / addInner x
                    else addW S x t / addOuter x) (S.slow.exponent j : ℝ) := by
                simpa [q, Q] using hpos
              rw [abs_of_pos hpos']
      _ ≤ ‖addAmp x‖ * Real.exp (addExpSum S.slow) :=
          mul_le_mul hχj hfactor' hpos.le (norm_nonneg _)
  have hstrict : ‖addAmp x‖ * Real.exp (addExpSum S.slow) <
      M.amp * Real.exp (addExpSum S.slow) :=
    mul_lt_mul_of_pos_right hχ (Real.exp_pos _)
  constructor
  · calc ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)‖
        ≤ ‖addAmp x‖ * Real.exp (addExpSum S.slow) := hnorm
      _ < M.amp * Real.exp (addExpSum S.slow) := hstrict
      _ ≤ min (min 1 S.profileRadius) S.stateRadius / 16 := hampExp
      _ ≤ S.profileRadius / 16 := by
        have : min (min 1 S.profileRadius) S.stateRadius ≤ S.profileRadius := hminRp
        exact div_le_div_of_nonneg_right this (by norm_num)
      _ < S.profileRadius / 2 := by linarith [S.profileRadius_positive]
  · simpa [q, Q] using hfactor

private theorem additiveRoom_stateDomain_mem {S : AdditiveASpec} (M : AddRoom S)
    {x : APoint S} (hx : x ∈ M.domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {v : ℝ} (hv : |v| < S.stateRadius) : (x, t, v) ∈ addStateDomain S := by
  have hx0 := hx
  obtain ⟨hthr, hqQ, hδ, hχ, _, hη⟩ := hx
  let q := addInner x
  let Q := addOuter x
  let δ := addDelta x
  have hq : 0 < q := by dsimp [q]; linarith [M.thr_large, hthr]
  have hqQ' : q < Q := by nlinarith [hq, hqQ]
  have hamp14 : M.amp < 1 / 4 := by
    have h := M.amp_le_min
    have hmin : min (min 1 S.profileRadius) S.stateRadius ≤ 1 :=
      (min_le_left _ _).trans (min_le_left _ _)
    calc M.amp ≤ min (min 1 S.profileRadius) S.stateRadius / 16 := h
      _ ≤ 1 / 16 := div_le_div_of_nonneg_right hmin (by norm_num)
      _ < 1 / 4 := by norm_num
  have hδ14 : |δ| < 1 / 4 := by dsimp [δ]; exact hδ.trans hamp14
  have htriple : addTriple S x ∈ endTriples := by
    refine ⟨hq, hqQ', hδ14⟩
  have hend := additiveOuterEnd_bounds hq hqQ' hδ14
  have hw : q ≤ addW S x t := by
    have hp : q < addEnd S x := by simpa [q, addEnd] using hend.1
    have hL : 0 < addEnd S x - q := by linarith
    by_cases hneg : S.sign = -1
    · rw [addW, if_pos hneg]
      have htL : 0 ≤ t * (addEnd S x - q) := mul_nonneg ht.1 hL.le
      change q ≤ q + t * (addEnd S x - q)
      nlinarith
    · rw [addW, if_neg hneg]
      have htL : t * (addEnd S x - q) ≤ addEnd S x - q :=
        (mul_le_mul_of_nonneg_right ht.2 hL.le).trans_eq (by ring)
      change q ≤ addEnd S x - t * (addEnd S x - q)
      nlinarith
  have hWpos : 0 < addW S x t := hq.trans_le hw
  have hprofile := additiveSlowProfiles_norm_lt M hx0 ht
  have hprofileHalf :
      ‖slowProfiles S.slow q Q (addW S x t) (addAmp x)‖ < S.profileRadius / 2 := by
    simpa [q, Q] using hprofile.1
  have hprofileC : ‖complexify (slowProfiles S.slow q Q (addW S x t) (addAmp x))‖ <
      S.profileRadius := by
    rw [norm_complexify]
    exact hprofileHalf.trans (by linarith [S.profileRadius_positive])
  have hηc : ‖complexify (addParam x) - complexify S.parameterCenter‖ <
      S.parameterRadius := by
    have heq : complexify (addParam x) - complexify S.parameterCenter =
        complexify (addParam x - S.parameterCenter) := by
      funext j
      simp [complexify]
    rw [heq, norm_complexify]
    exact hη.trans M.pSlack_small
  have hmem := S.larger_room
    (complexify (slowProfiles S.slow q Q (addW S x t) (addAmp x)))
    (v : ℂ) (complexify (addParam x)) hprofileC
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hv) hηc
  have harg : complexify (addArg S x t v) =
      Fin.append (Fin.append (complexify (slowProfiles S.slow q Q (addW S x t) (addAmp x)))
        (fun _ : Fin 1 => (v : ℂ))) (complexify (addParam x)) := by
    have hc : complexify (fun _ : Fin 1 => v) = (fun _ : Fin 1 => (v : ℂ)) := by
      funext j
      simp [complexify]
    simp [addArg, q, Q, complexify_append, hc]
  refine ⟨?_, hWpos, ?_⟩
  · simpa [addTriple, q, Q, δ] using htriple
  · rw [harg]
    exact hmem

private theorem additiveRealValue_state_lipschitz {S : AdditiveASpec}
    (E : Space S.slow.count) (η : Space S.ordinaryDimension)
    (hE : ‖E‖ < S.profileRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (z₁ z₂ : ℝ) (hz₁ : |z₁| ≤ S.stateRadius / 2)
    (hz₂ : |z₂| ≤ S.stateRadius / 2) :
    |S.field.realValue (Fin.append (Fin.append E (fun _ : Fin 1 => z₁)) η) -
      S.field.realValue (Fin.append (Fin.append E (fun _ : Fin 1 => z₂)) η)| ≤
        (4 * S.field.bound / S.stateRadius) * |z₁ - z₂| := by
  have hρ : 0 < S.stateRadius / 2 := half_pos S.stateRadius_positive
  have hEc : ‖complexify E‖ < S.profileRadius := by
    rw [norm_complexify]
    exact hE
  have hηc : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    have heq : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify]
    rw [heq, norm_complexify]
    exact hη
  let ψ : ℂ → ℂ := fun z => S.field.value
    (Fin.append (Fin.append (complexify E) (fun _ : Fin 1 => z)) (complexify η))
  have hargs : ∀ z : ℂ, AnalyticAt ℂ (fun z : ℂ =>
      Fin.append (Fin.append (complexify E) (fun _ : Fin 1 => z)) (complexify η)) z := by
    intro z
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun k => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun _ => ?_) k
      · simp only [Fin.append_left]
        exact analyticAt_const
      · simp only [Fin.append_left, Fin.append_right]
        exact analyticAt_id
    · simp only [Fin.append_right]
      exact analyticAt_const
  have hstate (z : ℂ) (hz : z ∈ Metric.ball (z₁ : ℂ) (S.stateRadius / 2)) :
      ‖z‖ < S.stateRadius := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz₁c : ‖(z₁ : ℂ)‖ ≤ S.stateRadius / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hz₁
    calc ‖z‖ = ‖(z - (z₁ : ℂ)) + (z₁ : ℂ)‖ := by congr 1 <;> ring
      _ ≤ ‖z - (z₁ : ℂ)‖ + ‖(z₁ : ℂ)‖ := norm_add_le _ _
      _ < S.stateRadius / 2 + S.stateRadius / 2 := add_lt_add_of_lt_of_le hz hz₁c
      _ = S.stateRadius := by ring
  have hroom (z : ℂ) (hz : z ∈ Metric.ball (z₁ : ℂ) (S.stateRadius / 2)) :
      (Fin.append (Fin.append (complexify E) (fun _ : Fin 1 => z))
        (complexify η)) ∈ S.field.domain := by
    exact S.larger_room (complexify E) z (complexify η) hEc (hstate z hz) hηc
  have hroom₂ : (Fin.append (Fin.append (complexify E) (fun _ : Fin 1 => (z₂ : ℂ)))
      (complexify η)) ∈ S.field.domain := by
    apply S.larger_room (complexify E) (z₂ : ℂ) (complexify η) hEc _ hηc
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |z₂| ≤ S.stateRadius / 2 := hz₂
    linarith [S.stateRadius_positive]
  have hψdiff : DifferentiableOn ℂ ψ (Metric.ball (z₁ : ℂ) (S.stateRadius / 2)) := by
    intro z hz
    exact (AnalyticAt.comp (g := S.field.value)
      (f := fun z : ℂ => Fin.append (Fin.append (complexify E) (fun _ : Fin 1 => z))
        (complexify η))
      (S.field.analytic _ (hroom z hz)) (hargs z)).differentiableAt.differentiableWithinAt
  have hmaps : Set.MapsTo ψ (Metric.ball (z₁ : ℂ) (S.stateRadius / 2))
      (Metric.closedBall (ψ z₁) (2 * S.field.bound)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖ψ z - ψ z₁‖ ≤ ‖ψ z‖ + ‖ψ z₁‖ := norm_sub_le _ _
      _ ≤ S.field.bound + S.field.bound := by
        exact add_le_add (S.field.bounded _ (hroom z hz))
          (S.field.bounded _ (hroom z₁ (by rw [Metric.mem_ball, dist_self]; exact hρ)))
      _ = 2 * S.field.bound := by ring
  have hreal (z : ℝ) :
      S.field.realValue (Fin.append (Fin.append E (fun _ : Fin 1 => z)) η) =
        (ψ (z : ℂ)).re := by
    change (S.field.value (complexify (Fin.append (Fin.append E (fun _ : Fin 1 => z)) η))).re = _
    rw [complexify_append, complexify_append]
    rfl
  have hnear : |z₁ - z₂| < S.stateRadius / 2 ∨ S.stateRadius / 2 ≤ |z₁ - z₂| :=
    lt_or_ge _ _
  have hnorm : ‖ψ (z₁ : ℂ) - ψ (z₂ : ℂ)‖ ≤
      (4 * S.field.bound / S.stateRadius) * |z₁ - z₂| := by
    rcases hnear with hsmall | hlarge
    · have hz₂ball : (z₂ : ℂ) ∈ Metric.ball (z₁ : ℂ) (S.stateRadius / 2) := by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_comm]
        exact hsmall
      have hSch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hψdiff hmaps hz₂ball
      have hdisteq : ‖ψ (z₁ : ℂ) - ψ (z₂ : ℂ)‖ =
          dist (ψ (z₂ : ℂ)) (ψ (z₁ : ℂ)) := by
        calc ‖ψ (z₁ : ℂ) - ψ (z₂ : ℂ)‖ = ‖-(ψ (z₂ : ℂ) - ψ (z₁ : ℂ))‖ := by
              congr 1
              ring
          _ = ‖ψ (z₂ : ℂ) - ψ (z₁ : ℂ)‖ := norm_neg _
          _ = dist (ψ (z₂ : ℂ)) (ψ (z₁ : ℂ)) := (dist_eq_norm _ _).symm
      have hzdist : dist (z₂ : ℂ) (z₁ : ℂ) = |z₁ - z₂| := by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm]
      have hcoef : 2 * S.field.bound / (S.stateRadius / 2) =
          4 * S.field.bound / S.stateRadius := by field_simp; ring
      calc ‖ψ (z₁ : ℂ) - ψ (z₂ : ℂ)‖ = dist (ψ (z₂ : ℂ)) (ψ (z₁ : ℂ)) := hdisteq
        _ ≤ (2 * S.field.bound / (S.stateRadius / 2)) * dist (z₂ : ℂ) (z₁ : ℂ) := hSch
        _ = (4 * S.field.bound / S.stateRadius) * |z₁ - z₂| := by rw [hzdist, hcoef]
    · have htriv : ‖ψ (z₁ : ℂ) - ψ (z₂ : ℂ)‖ ≤ 2 * S.field.bound := by
        calc ‖ψ (z₁ : ℂ) - ψ (z₂ : ℂ)‖ ≤ ‖ψ (z₁ : ℂ)‖ + ‖ψ (z₂ : ℂ)‖ := norm_sub_le _ _
          _ ≤ S.field.bound + S.field.bound := by
            exact add_le_add
              (S.field.bounded _ (hroom z₁ (by rw [Metric.mem_ball, dist_self]; exact hρ)))
              (S.field.bounded _ hroom₂)
          _ = 2 * S.field.bound := by ring
      have hcoef : 0 ≤ 4 * S.field.bound / S.stateRadius :=
        div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
          S.stateRadius_positive.le
      calc ‖ψ (z₁ : ℂ) - ψ (z₂ : ℂ)‖ ≤ 2 * S.field.bound := htriv
        _ = (4 * S.field.bound / S.stateRadius) * (S.stateRadius / 2) := by
          field_simp [ne_of_gt S.stateRadius_positive]
          ring
        _ ≤ (4 * S.field.bound / S.stateRadius) * |z₁ - z₂| :=
          mul_le_mul_of_nonneg_left hlarge hcoef
  rw [hreal z₁, hreal z₂, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hnorm

private theorem additiveRoom_field_decompose {S : AdditiveASpec} (x : APoint S)
    (t v : ℝ) (L q : ℝ) (hL : addEnd S x - addInner x = L)
    (hq : addInner x = q) (hss : S.sign * S.sign = 1) :
    addField S x t v = -L * (1 + addDelta x * q / addW S x t) * v +
      (-S.sign) * L * S.field.realValue (addArg S x t v) / addW S x t := by
  unfold addField
  have hprod : (-S.sign) * S.sign = -1 := by nlinarith [hss]
  calc (-S.sign) * (addEnd S x - addInner x) *
        (S.sign * (1 + addDelta x * addInner x / addW S x t) * v +
          S.field.realValue (addArg S x t v) / addW S x t)
      = ((-S.sign) * S.sign) * L * (1 + addDelta x * q / addW S x t) * v +
          (-S.sign) * L * S.field.realValue (addArg S x t v) / addW S x t := by
        rw [hL, hq]
        ring
    _ = -L * (1 + addDelta x * q / addW S x t) * v +
          (-S.sign) * L * S.field.realValue (addArg S x t v) / addW S x t := by
        rw [hprod]
        ring

private def additiveSlowAnchor (S : AdditiveASpec) (j : Fin S.slow.count)
    (q Q : ℝ) : ℝ := if S.slow.exponent j < 0 then q else Q

private def additiveSlowFactor (S : AdditiveASpec) (j : Fin S.slow.count)
    (q Q w : ℝ) : ℝ :=
  Real.rpow (w / additiveSlowAnchor S j q Q) (S.slow.exponent j : ℝ)

private def additiveSlowPrimitive (S : AdditiveASpec) (j : Fin S.slow.count)
    (q Q w : ℝ) : ℝ :=
  additiveSlowFactor S j q Q w / (S.slow.exponent j : ℝ)

private theorem additiveSlowPrimitive_hasDerivAt {S : AdditiveASpec}
    (j : Fin S.slow.count) {q Q w : ℝ} (hq : 0 < q) (hQ : 0 < Q) (hw : 0 < w) :
    HasDerivAt (additiveSlowPrimitive S j q Q)
      (additiveSlowFactor S j q Q w / w) w := by
  let a := additiveSlowAnchor S j q Q
  let e : ℝ := (S.slow.exponent j : ℝ)
  have ha : 0 < a := by
    dsimp [a, additiveSlowAnchor]
    split_ifs <;> assumption
  have he : e ≠ 0 := by
    dsimp [e]
    exact_mod_cast S.slow.nonzero j
  have hb : 0 < w / a := div_pos hw ha
  have hlin : HasDerivAt (fun z : ℝ => z / a) (1 / a) w :=
    (hasDerivAt_id w).div_const a
  have hpow := (Real.hasDerivAt_rpow_const (p := e) (Or.inl hb.ne')).comp w hlin
  have hdiv := hpow.div_const e
  have hderiv :
      (e * Real.rpow (w / a) (e - 1) * (1 / a)) / e =
        Real.rpow (w / a) e / w := by
    change (e * (w / a) ^ (e - 1) * (1 / a)) / e = (w / a) ^ e / w
    rw [Real.rpow_sub_one hb.ne']
    field_simp [he, ha.ne', hw.ne']
  have hres := hdiv.congr_deriv hderiv
  have hres' : HasDerivAt (fun z : ℝ => (z / a) ^ e / e) ((w / a) ^ e / w) w := by
    simpa [Function.comp_def] using hres
  have hfun : (fun z : ℝ => additiveSlowPrimitive S j q Q z) =
      (fun z : ℝ => (z / a) ^ e / e) := by
    funext z
    simp [additiveSlowPrimitive, additiveSlowFactor, additiveSlowAnchor, a, e,
      Real.rpow_eq_pow]
  have hderiv' : additiveSlowFactor S j q Q w / w = (w / a) ^ e / w := by
    simp [additiveSlowFactor, additiveSlowAnchor, a, e, Real.rpow_eq_pow]
  change HasDerivAt (fun z : ℝ => additiveSlowPrimitive S j q Q z)
    (additiveSlowFactor S j q Q w / w) w
  rw [hfun, hderiv']
  exact hres'

private theorem hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun u => ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (hasDerivAt_const t (0 : ℝ))
  | @insert i s hi ih =>
      have hrest : ∀ j ∈ s, HasDerivAt (f j) (f' j) t := fun j hj =>
        hf j (Finset.mem_insert_of_mem hj)
      have hs := (hf i (Finset.mem_insert_self i s)).add (ih hrest)
      have hfun : f i + (fun u => ∑ j ∈ s, f j u) =
          (fun u => f i u + ∑ j ∈ s, f j u) := by
        funext u
        rfl
      rw [hfun] at hs
      simpa [Finset.sum_insert hi, Pi.add_apply] using hs

private theorem additiveSchwarz_bound {S : AdditiveASpec}
    (E : Space S.slow.count) (v : ℝ) (η : Space S.ordinaryDimension)
    (hE : ‖E‖ < S.profileRadius / 2) (hv : |v| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    |S.field.realValue (Fin.append (Fin.append E (fun _ : Fin 1 => v)) η)| ≤
      (2 * S.field.bound / S.profileRadius) * ‖E‖ := by
  have hρ : 0 < S.profileRadius := S.profileRadius_positive
  have hB : 0 ≤ S.field.bound := S.field.bound_positive.le
  have hηc : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    have heq : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify]
    rw [heq, norm_complexify]
    exact hη
  let ARGS : ℂ → ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) := fun lam =>
    Fin.append (Fin.append (lam • complexify E) (fun _ : Fin 1 => (v : ℂ)))
      (complexify η)
  let ψ : ℂ → ℂ := fun lam => S.field.value (ARGS lam)
  have hψ0 : ψ 0 = 0 := by
    have hz := S.zero_profiles (v : ℂ) (complexify η)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hv) hηc
    simpa [ψ, ARGS] using hz
  have hARGS1 : ARGS 1 = complexify (Fin.append (Fin.append E (fun _ : Fin 1 => v)) η) := by
    have hc : complexify (fun _ : Fin 1 => v) = (fun _ : Fin 1 => (v : ℂ)) := by
      funext j
      simp [complexify]
    simp [ARGS, complexify_append, hc]
  have hval1 : S.field.realValue (Fin.append (Fin.append E (fun _ : Fin 1 => v)) η) =
      (ψ 1).re := by
    simp only [BoundedAnalyticField.realValue, ψ]
    rw [hARGS1]
    rfl
  set s := ‖E‖ with hs
  by_cases hs0 : s = 0
  · have hE0 : E = 0 := norm_eq_zero.mp hs0
    have hc0 : complexify (0 : Space S.slow.count) = 0 := by
      funext j
      simp [complexify]
    have hψ1 : ψ 1 = ψ 0 := by
      simp [ψ, ARGS, hE0, hc0]
    rw [hval1, hψ1, hψ0]
    have hC : 0 ≤ 2 * S.field.bound / S.profileRadius :=
      div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
        S.profileRadius_positive.le
    simpa using mul_nonneg hC (norm_nonneg E)
  have hspos : 0 < s := lt_of_le_of_ne (norm_nonneg E) (Ne.symm hs0)
  set R := S.profileRadius / (2 * s) with hR
  have hR1 : 1 < R := by
    rw [hR]
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith [hE]
  have hRs : R * s = S.profileRadius / 2 := by
    rw [hR]
    field_simp
  have hroom : ∀ lam ∈ Metric.ball (0 : ℂ) R, ARGS lam ∈ S.field.domain := by
    intro lam hlam
    rw [Metric.mem_ball, dist_zero_right] at hlam
    have hscale : ‖lam‖ * s < S.profileRadius / 2 := by
      have := mul_lt_mul_of_pos_right hlam hspos
      rwa [hRs] at this
    have hEscaled : ‖lam • complexify E‖ < S.profileRadius := by
      rw [norm_smul, norm_complexify]
      calc ‖lam‖ * ‖E‖ ≤ ‖lam‖ * s := by rw [hs]
        _ < S.profileRadius / 2 := hscale
        _ < S.profileRadius := by linarith
    have hV : ‖(v : ℂ)‖ < S.stateRadius := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hv
    have h := S.larger_room (lam • complexify E) (v : ℂ) (complexify η) hEscaled hV hηc
    simpa only [ARGS] using h
  have hARGSan : ∀ lam : ℂ, AnalyticAt ℂ ARGS lam := by
    intro lam
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun k => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun _ => ?_) k
      · simp only [ARGS, Fin.append_left, Pi.smul_apply, smul_eq_mul]
        exact analyticAt_id.mul analyticAt_const
      · simp only [ARGS, Fin.append_left, Fin.append_right]
        exact analyticAt_const
    · simp only [ARGS, Fin.append_right]
      exact analyticAt_const
  have hdiff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) R) := by
    intro lam hlam
    exact (AnalyticAt.comp (g := S.field.value) (f := ARGS)
      (S.field.analytic _ (hroom lam hlam)) (hARGSan lam)).differentiableAt.differentiableWithinAt
  have hmaps : Set.MapsTo ψ (Metric.ball (0 : ℂ) R)
      (Metric.closedBall (ψ 0) S.field.bound) := by
    intro lam hlam
    rw [Metric.mem_closedBall, hψ0, dist_zero_right]
    exact S.field.bounded _ (hroom lam hlam)
  have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    exact hR1
  have hSch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1mem
  rw [hψ0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hSch
  rw [hval1]
  have hre : |(ψ 1).re| ≤ ‖ψ 1‖ := Complex.abs_re_le_norm _
  have hReq : S.field.bound / R = (2 * S.field.bound / S.profileRadius) * s := by
    rw [hR]
    field_simp
  exact hre.trans (hReq ▸ hSch)

/- The field vanishes when all slow profiles vanish, so a one-variable Schwarz
estimate bounds its forcing linearly in the profile amplitudes. An integrated
power-profile barrier then keeps a clamped Picard solution inside the state
disk and makes the clamps inactive throughout the passage. -/
set_option maxHeartbeats 1000000
/-- Every admitted point has a damped additive passage in a quarter of the
state disk. -/
theorem AddRoom.exists_solution {S : AdditiveASpec} (M : AddRoom S) {x : APoint S}
    (hx : x ∈ M.domain) :
    ∃ y : ℝ → ℝ, y 0 = addInput x ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt y (addField S x t (y t)) t ∧ |y t| ≤ S.stateRadius / 4 := by
  have hx0 := hx
  obtain ⟨hthr, hqQ, hδ, hχ, hv₀, hη⟩ := hx
  let q := addInner x
  let Q := addOuter x
  let δ := addDelta x
  let p := addEnd S x
  let L := p - q
  have hq : 0 < q := by dsimp [q]; linarith [M.thr_large, hthr]
  have hqQ' : q < Q := by nlinarith [hq, hqQ]
  have hQ : 0 < Q := hq.trans hqQ'
  have hamp14 : M.amp < 1 / 4 := by
    have h := M.amp_le_min
    have hmin : min (min 1 S.profileRadius) S.stateRadius ≤ 1 :=
      (min_le_left _ _).trans (min_le_left _ _)
    calc M.amp ≤ min (min 1 S.profileRadius) S.stateRadius / 16 := h
      _ ≤ 1 / 16 := div_le_div_of_nonneg_right hmin (by norm_num)
      _ < 1 / 4 := by norm_num
  have hδ14 : |δ| < 1 / 4 := by dsimp [δ]; exact hδ.trans hamp14
  have hend := additiveOuterEnd_bounds hq hqQ' hδ14
  have hpq : q < p := by simpa [p, q, addEnd] using hend.1
  have hpQ : 3 * p ≤ 4 * Q := by simpa [p, Q, addEnd] using hend.2.2
  have hL : 0 < L := by dsimp [L]; linarith
  have hss : S.sign * S.sign = 1 := by
    rcases S.sign_choice with h | h <;> simp [h]
  have hsignAbs : |S.sign| = 1 := by
    rcases S.sign_choice with h | h <;> simp [h]
  have hηsmall : ‖addParam x - S.parameterCenter‖ < S.parameterRadius :=
    hη.trans M.pSlack_small
  have hampState : M.amp ≤ S.stateRadius / 16 := by
    have hmin := M.amp_le_min
    have hR : min (min 1 S.profileRadius) S.stateRadius ≤ S.stateRadius := min_le_right _ _
    exact hmin.trans (div_le_div_of_nonneg_right hR (by norm_num))
  have hampProfile : M.amp ≤ S.profileRadius / 16 := by
    have hmin := M.amp_le_min
    have hR : min (min 1 S.profileRadius) S.stateRadius ≤ S.profileRadius :=
      (min_le_left _ _).trans (min_le_right _ _)
    exact hmin.trans (div_le_div_of_nonneg_right hR (by norm_num))
  have hinputSmall : |addInput x| < S.stateRadius / 16 := by
    exact lt_of_lt_of_le hv₀ hampState
  have hWrange : ∀ t ∈ Icc (0 : ℝ) 1,
      q ≤ addW S x t ∧ addW S x t ≤ p := by
    intro t ht
    by_cases hneg : S.sign = -1
    · rw [addW, if_pos hneg]
      constructor
      · change q ≤ q + t * L
        nlinarith [mul_nonneg ht.1 hL.le]
      · change q + t * L ≤ p
        nlinarith [mul_le_mul_of_nonneg_left ht.2 hL.le]
    · rw [addW, if_neg hneg]
      constructor
      · change q ≤ p - t * L
        nlinarith [mul_le_mul_of_nonneg_right ht.2 hL.le]
      · change p - t * L ≤ p
        nlinarith [mul_nonneg ht.1 hL.le]
  have hRhalf : 0 < S.stateRadius / 2 := half_pos S.stateRadius_positive
  have hab : -(S.stateRadius / 2) ≤ S.stateRadius / 2 := by linarith
  let cl : ℝ → ℝ := Hilbert16.TerminalAnnuli.scalarClamp
    (-(S.stateRadius / 2)) (S.stateRadius / 2) hab
  let tc : ℝ → ℝ := Hilbert16.TerminalAnnuli.scalarClamp 0 1 zero_le_one
  have hclMem : ∀ v, |cl v| ≤ S.stateRadius / 2 := by
    intro v
    have h := Hilbert16.TerminalAnnuli.scalarClamp_mem
      (-(S.stateRadius / 2)) (S.stateRadius / 2) hab v
    rw [abs_le]
    exact ⟨h.1, h.2⟩
  have hclLt : ∀ v, |cl v| < S.stateRadius := by
    intro v
    exact (hclMem v).trans_lt (by linarith [S.stateRadius_positive])
  have htcMem : ∀ t, tc t ∈ Icc (0 : ℝ) 1 :=
    fun t => Hilbert16.TerminalAnnuli.scalarClamp_mem 0 1 zero_le_one t
  have htcId : ∀ t ∈ Icc (0 : ℝ) 1, tc t = t := fun t ht =>
    Hilbert16.TerminalAnnuli.scalarClamp_eq_self 0 1 zero_le_one ht
  have hclId : ∀ v, |v| ≤ S.stateRadius / 2 → cl v = v := by
    intro v hv
    apply Hilbert16.TerminalAnnuli.scalarClamp_eq_self
    exact ⟨(abs_le.mp hv).1, (abs_le.mp hv).2⟩
  have htcCont : Continuous tc :=
    (Hilbert16.TerminalAnnuli.scalarClamp_lipschitz 0 1 zero_le_one).continuous
  set g : ℝ → ℝ → ℝ := fun t v => addField S x (tc t) (cl v)
  have hLdef : addEnd S x - addInner x = L := by rfl
  have hqdef : addInner x = q := by rfl
  have hKreal : 0 ≤ L * (1 + |δ|) + L / q * (4 * S.field.bound / S.stateRadius) :=
    add_nonneg (mul_nonneg hL.le (by positivity))
      (mul_nonneg (div_nonneg hL.le hq.le)
        (div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
          S.stateRadius_positive.le))
  let K : ℝ≥0 := ⟨L * (1 + |δ|) + L / q * (4 * S.field.bound / S.stateRadius), hKreal⟩
  have hLip : ∀ t ∈ Icc (-1 : ℝ) 2, LipschitzWith K (g t) := by
    intro t _
    apply LipschitzWith.of_dist_le_mul
    intro v₁ v₂
    let s := tc t
    let z₁ := cl v₁
    let z₂ := cl v₂
    have hs : s ∈ Icc (0 : ℝ) 1 := htcMem t
    have hw := hWrange s hs
    have hWpos : 0 < addW S x s := hq.trans_le hw.1
    have hqW : q / addW S x s ≤ 1 := (div_le_iff₀ hWpos).2 (by linarith [hw.1])
    have hδW : |δ * q / addW S x s| ≤ |δ| := by
      calc |δ * q / addW S x s| = |δ| * (q / addW S x s) := by
            rw [abs_div, abs_mul, abs_of_pos hq, abs_of_pos hWpos]
            ring
        _ ≤ |δ| := mul_le_of_le_one_right (abs_nonneg δ) hqW
    have hA : |1 + δ * q / addW S x s| ≤ 1 + |δ| := by
      calc |1 + δ * q / addW S x s| ≤ |1| + |δ * q / addW S x s| := abs_add_le _ _
        _ ≤ 1 + |δ| := by simpa using add_le_add_left hδW 1
    have hcoeffLin : |-L * (1 + δ * q / addW S x s)| ≤ L * (1 + |δ|) := by
      rw [abs_mul, abs_neg, abs_of_pos hL]
      exact mul_le_mul_of_nonneg_left hA hL.le
    have hcoeffForce : |(-S.sign) * L / addW S x s| ≤ L / q := by
      rw [abs_div, abs_mul, abs_neg, hsignAbs, abs_of_pos hL, abs_of_pos hWpos]
      simp only [one_mul]
      apply (div_le_div_iff₀ hWpos hq).2
      exact mul_le_mul_of_nonneg_left hw.1 hL.le
    have hprof := additiveSlowProfiles_norm_lt (M := M) (x := x) hx0 hs
    have hprofHalf :
        ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x s) (addAmp x)‖ <
          S.profileRadius / 2 := by simpa [q, Q] using hprof.1
    have hprofRp :
        ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x s) (addAmp x)‖ <
          S.profileRadius := hprofHalf.trans (by linarith [S.profileRadius_positive])
    have hparams := additiveRealValue_state_lipschitz
      (slowProfiles S.slow (addInner x) (addOuter x) (addW S x s) (addAmp x))
      (addParam x) hprofRp hηsmall z₁ z₂
      (by simpa [z₁] using hclMem v₁) (by simpa [z₂] using hclMem v₂)
    have hgdiff : |S.field.realValue (addArg S x s z₁) -
        S.field.realValue (addArg S x s z₂)| ≤
        (4 * S.field.bound / S.stateRadius) * |z₁ - z₂| := by
      simpa [addArg] using hparams
    have hdecomp₁ := additiveRoom_field_decompose (S := S) x s z₁ L q hLdef hqdef hss
    have hdecomp₂ := additiveRoom_field_decompose (S := S) x s z₂ L q hLdef hqdef hss
    have hlin : |-L * (1 + δ * q / addW S x s) * z₁ -
        (-L * (1 + δ * q / addW S x s) * z₂)| ≤
        L * (1 + |δ|) * |z₁ - z₂| := by
      rw [show -L * (1 + δ * q / addW S x s) * z₁ -
          (-L * (1 + δ * q / addW S x s) * z₂) =
            (-L * (1 + δ * q / addW S x s)) * (z₁ - z₂) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right hcoeffLin (abs_nonneg _)
    have hforcelin :
        |((-S.sign) * L / addW S x s) *
          (S.field.realValue (addArg S x s z₁) - S.field.realValue (addArg S x s z₂))| ≤
            (L / q) * (4 * S.field.bound / S.stateRadius) * |z₁ - z₂| := by
      rw [abs_mul]
      calc |(-S.sign) * L / addW S x s| *
            |S.field.realValue (addArg S x s z₁) - S.field.realValue (addArg S x s z₂)|
          ≤ (L / q) *
              |S.field.realValue (addArg S x s z₁) - S.field.realValue (addArg S x s z₂)| :=
            mul_le_mul_of_nonneg_right hcoeffForce (abs_nonneg _)
        _ ≤ (L / q) * ((4 * S.field.bound / S.stateRadius) * |z₁ - z₂|) :=
            mul_le_mul_of_nonneg_left hgdiff (div_nonneg hL.le hq.le)
        _ = _ := by ring
    have hclip : |z₁ - z₂| ≤ |v₁ - v₂| := by
      have h := (Hilbert16.TerminalAnnuli.scalarClamp_lipschitz
        (-(S.stateRadius / 2)) (S.stateRadius / 2) hab).dist_le_mul v₁ v₂
      simpa [z₁, z₂, Real.dist_eq] using h
    have hdiffEq : g t v₁ - g t v₂ =
        (-L * (1 + δ * q / addW S x s) * z₁ -
          (-L * (1 + δ * q / addW S x s) * z₂)) +
          ((-S.sign) * L / addW S x s) *
            (S.field.realValue (addArg S x s z₁) - S.field.realValue (addArg S x s z₂)) := by
      dsimp [g, s, z₁, z₂]
      rw [hdecomp₁, hdecomp₂]
      ring
    have hdistZ : |g t v₁ - g t v₂| ≤
        (L * (1 + |δ|) + L / q * (4 * S.field.bound / S.stateRadius)) * |z₁ - z₂| := by
      rw [hdiffEq]
      calc |(-L * (1 + δ * q / addW S x s) * z₁ -
              (-L * (1 + δ * q / addW S x s) * z₂)) +
              ((-S.sign) * L / addW S x s) *
                (S.field.realValue (addArg S x s z₁) -
                  S.field.realValue (addArg S x s z₂))|
          ≤ |(-L * (1 + δ * q / addW S x s) * z₁ -
              (-L * (1 + δ * q / addW S x s) * z₂))| +
              |((-S.sign) * L / addW S x s) *
                (S.field.realValue (addArg S x s z₁) -
                  S.field.realValue (addArg S x s z₂))| := abs_add_le _ _
        _ ≤ L * (1 + |δ|) * |z₁ - z₂| +
              (L / q) * (4 * S.field.bound / S.stateRadius) * |z₁ - z₂| :=
                add_le_add hlin hforcelin
        _ = (L * (1 + |δ|) + L / q * (4 * S.field.bound / S.stateRadius)) *
              |z₁ - z₂| := by ring
    have hdistAbs : |g t v₁ - g t v₂| ≤
          (L * (1 + |δ|) + L / q * (4 * S.field.bound / S.stateRadius)) * |z₁ - z₂| := hdistZ
    have hdistAbs' : |g t v₁ - g t v₂| ≤
        (L * (1 + |δ|) + L / q * (4 * S.field.bound / S.stateRadius)) * |v₁ - v₂| :=
      hdistAbs.trans (mul_le_mul_of_nonneg_left hclip hKreal)
    rw [Real.dist_eq, Real.dist_eq]
    change |g t v₁ - g t v₂| ≤
      (L * (1 + |δ|) + L / q * (4 * S.field.bound / S.stateRadius)) * |v₁ - v₂|
    exact hdistAbs'
  have hcont : ∀ v, ContinuousOn (fun t => g t v) (Icc (-1 : ℝ) 2) := by
    intro v
    have hF : ContinuousOn (fun s => addField S x s (cl v)) (Icc (0 : ℝ) 1) := by
      intro s hs
      have hmem := additiveRoom_stateDomain_mem M hx0 hs (hclLt v)
      have hWanalytic : AnalyticAt ℝ (fun u : ℝ => addW S x u) s := by
        by_cases hneg : S.sign = -1
        · have hlin : AnalyticAt ℝ (fun u : ℝ => q + u * L) s :=
            analyticAt_const.add (analyticAt_id.mul analyticAt_const)
          simpa [addW, hneg, q, p, L] using hlin
        · have hlin : AnalyticAt ℝ (fun u : ℝ => p - u * L) s :=
            analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
          simpa [addW, hneg, p, q, L] using hlin
      have hprofileCoord : ∀ j : Fin S.slow.count,
          AnalyticAt ℝ (fun u : ℝ => slowProfiles S.slow (addInner x) (addOuter x)
            (addW S x u) (addAmp x) j) s := by
        intro j
        simp only [slowProfiles]
        by_cases hneg : S.slow.exponent j < 0
        · have hbase : 0 < addW S x s / addInner x :=
            div_pos (hq.trans_le (hWrange s hs).1) hq
          have hratio : AnalyticAt ℝ (fun u : ℝ => addW S x u / addInner x) s :=
            hWanalytic.div analyticAt_const hq.ne'
          have hpow := AnalyticAt.comp
            (g := fun u : ℝ => Real.rpow u (S.slow.exponent j : ℝ))
            (f := fun u : ℝ => addW S x u / addInner x)
            (rpow_analyticAt_of_pos hbase (S.slow.exponent j : ℝ)) hratio
          have hcoeff : AnalyticAt ℝ (fun _ : ℝ => addAmp x j) s := analyticAt_const
          have hprod := hcoeff.mul hpow
          have hprod' : AnalyticAt ℝ
              (fun u : ℝ => addAmp x j * (addW S x u / addInner x) ^
                (S.slow.exponent j : ℝ)) s := by
            convert hprod using 1
            funext u
            rfl
          simpa [hneg, Real.rpow_eq_pow] using hprod'
        · have hbase : 0 < addW S x s / addOuter x :=
            div_pos (hq.trans_le (hWrange s hs).1) hQ
          have hratio : AnalyticAt ℝ (fun u : ℝ => addW S x u / addOuter x) s :=
            hWanalytic.div analyticAt_const hQ.ne'
          have hpow := AnalyticAt.comp
            (g := fun u : ℝ => Real.rpow u (S.slow.exponent j : ℝ))
            (f := fun u : ℝ => addW S x u / addOuter x)
            (rpow_analyticAt_of_pos hbase (S.slow.exponent j : ℝ)) hratio
          have hcoeff : AnalyticAt ℝ (fun _ : ℝ => addAmp x j) s := analyticAt_const
          have hprod := hcoeff.mul hpow
          have hprod' : AnalyticAt ℝ
              (fun u : ℝ => addAmp x j * (addW S x u / addOuter x) ^
                (S.slow.exponent j : ℝ)) s := by
            convert hprod using 1
            funext u
            rfl
          simpa [hneg, Real.rpow_eq_pow] using hprod'
      have harg : AnalyticAt ℝ (fun u : ℝ => addArg S x u (cl v)) s := by
        refine AnalyticAt.pi fun i => ?_
        refine Fin.addCases (fun k => ?_) (fun l => ?_) i
        · refine Fin.addCases (fun j => ?_) (fun _ => ?_) k
          · simp only [addArg, Fin.append_left]
            exact hprofileCoord j
          · simp only [addArg, Fin.append_left, Fin.append_right]
            exact analyticAt_const
        · simp only [addArg, Fin.append_right]
          exact analyticAt_const
      have hrealAt : AnalyticAt ℝ
          (fun u : ℝ => S.field.realValue (addArg S x u (cl v))) s :=
        AnalyticAt.comp (g := S.field.realValue)
          (f := fun u : ℝ => addArg S x u (cl v))
          (boundedField_realValue_analytic S.field (addArg S x s (cl v)) hmem.2.2) harg
      have hWAt : ContinuousAt (fun u : ℝ => addW S x u) s := hWanalytic.continuousAt
      have hWne : addW S x s ≠ 0 := ne_of_gt (hq.trans_le (hWrange s hs).1)
      have hratioAt : ContinuousAt
          (fun u : ℝ => addDelta x * addInner x / addW S x u) s :=
        continuousAt_const.div hWAt hWne
      have hlinCoeff : ContinuousAt
          (fun u : ℝ => S.sign * (1 + addDelta x * addInner x / addW S x u)) s := by
        have hsignAt : ContinuousAt (fun _ : ℝ => S.sign) s := continuousAt_const
        exact hsignAt.mul (continuousAt_const.add hratioAt)
      have hlinearAt : ContinuousAt
          (fun u : ℝ => S.sign * (1 + addDelta x * addInner x / addW S x u) * cl v) s := by
        have hvAt : ContinuousAt (fun _ : ℝ => cl v) s := continuousAt_const
        exact hlinCoeff.mul hvAt
      have hvalueAt : ContinuousAt
          (fun u : ℝ => S.field.realValue (addArg S x u (cl v))) s := hrealAt.continuousAt
      have hforceAt : ContinuousAt
          (fun u : ℝ => S.field.realValue (addArg S x u (cl v)) / addW S x u) s :=
        hvalueAt.div hWAt hWne
      have hFAt : ContinuousAt (fun u : ℝ => addField S x u (cl v)) s := by
        change ContinuousAt (fun u : ℝ => (-S.sign) * (addEnd S x - addInner x) *
          (S.sign * (1 + addDelta x * addInner x / addW S x u) * cl v +
            S.field.realValue (addArg S x u (cl v)) / addW S x u)) s
        exact continuousAt_const.mul (hlinearAt.add hforceAt)
      exact hFAt.continuousWithinAt
    exact (hF.comp_continuous htcCont htcMem).continuousOn
  have hLbnonneg : 0 ≤ L * (1 + |δ|) * S.stateRadius + L / q * S.field.bound := by
    apply add_nonneg
    · exact mul_nonneg (mul_nonneg hL.le (by positivity)) S.stateRadius_positive.le
    · exact mul_nonneg (div_nonneg hL.le hq.le) S.field.bound_positive.le
  set Lb : ℝ≥0 := ⟨L * (1 + |δ|) * S.stateRadius + L / q * S.field.bound, hLbnonneg⟩
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ v, |g t v| ≤ Lb := by
    intro t _ v
    let s := tc t
    let z := cl v
    have hs : s ∈ Icc (0 : ℝ) 1 := htcMem t
    have hw := hWrange s hs
    have hWpos : 0 < addW S x s := hq.trans_le hw.1
    have hmem := additiveRoom_stateDomain_mem M hx0 hs (hclLt v)
    have hreal : |S.field.realValue (addArg S x s z)| ≤ S.field.bound := by
      have hb := S.field.bounded _ hmem.2.2
      calc |S.field.realValue (addArg S x s z)| =
            |(S.field.value (complexify (addArg S x s z))).re| := rfl
        _ ≤ ‖S.field.value (complexify (addArg S x s z))‖ := Complex.abs_re_le_norm _
        _ ≤ S.field.bound := hb
    have hqW : q / addW S x s ≤ 1 := (div_le_iff₀ hWpos).2 (by linarith [hw.1])
    have hδW : |δ * q / addW S x s| ≤ |δ| := by
      calc |δ * q / addW S x s| = |δ| * (q / addW S x s) := by
            rw [abs_div, abs_mul, abs_of_pos hq, abs_of_pos hWpos]
            ring
        _ ≤ |δ| := mul_le_of_le_one_right (abs_nonneg δ) hqW
    have hA : |1 + δ * q / addW S x s| ≤ 1 + |δ| := by
      calc |1 + δ * q / addW S x s| ≤ |1| + |δ * q / addW S x s| := abs_add_le _ _
        _ ≤ 1 + |δ| := by simpa using add_le_add_left hδW 1
    have hcoeff : |(-S.sign) * L / addW S x s| ≤ L / q := by
      rw [abs_div, abs_mul, abs_neg, hsignAbs, abs_of_pos hL, abs_of_pos hWpos]
      simp only [one_mul]
      apply (div_le_div_iff₀ hWpos hq).2
      nlinarith [mul_le_mul_of_nonneg_left hw.1 hL.le]
    have hdecomp := additiveRoom_field_decompose (S := S) x s z L q hLdef hqdef hss
    have hlin : |-L * (1 + δ * q / addW S x s) * z| ≤
        L * (1 + |δ|) * S.stateRadius := by
      have hz : |z| ≤ S.stateRadius := by
        have := hclMem v
        dsimp [z]
        linarith [S.stateRadius_positive]
      calc |-L * (1 + δ * q / addW S x s) * z| =
            L * |1 + δ * q / addW S x s| * |z| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos hL]
        _ ≤ L * (1 + |δ|) * |z| := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hA hL.le) (abs_nonneg _)
        _ ≤ L * (1 + |δ|) * S.stateRadius := by
          exact mul_le_mul_of_nonneg_left hz (by positivity)
    have hforce : |((-S.sign) * L * S.field.realValue (addArg S x s z) /
        addW S x s)| ≤ (L / q) * S.field.bound := by
      have heq : (-S.sign) * L * S.field.realValue (addArg S x s z) /
          addW S x s = ((-S.sign) * L / addW S x s) *
            S.field.realValue (addArg S x s z) := by ring
      rw [heq, abs_mul]
      calc |(-S.sign) * L / addW S x s| *
            |S.field.realValue (addArg S x s z)|
          ≤ (L / q) * |S.field.realValue (addArg S x s z)| :=
            mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
        _ ≤ (L / q) * S.field.bound :=
            mul_le_mul_of_nonneg_left hreal (div_nonneg hL.le hq.le)
    change |addField S x s z| ≤ Lb
    rw [hdecomp]
    calc |-L * (1 + addDelta x * q / addW S x s) * z +
            (-S.sign) * L * S.field.realValue (addArg S x s z) / addW S x s|
        ≤ |-L * (1 + δ * q / addW S x s) * z| +
            |(-S.sign) * L * S.field.realValue (addArg S x s z) / addW S x s| := abs_add_le _ _
      _ ≤ L * (1 + |δ|) * S.stateRadius + (L / q) * S.field.bound :=
          add_le_add hlin hforce
  obtain ⟨y, hy0, hy⟩ :=
    Hilbert16.TerminalAnnuli.exists_scalar_solution_on_unit_interval g Lb K hLip hcont hbound
      (addInput x)
  let orient : ℝ := if S.sign = -1 then 1 else -1
  let wext : ℝ → ℝ := fun t => addW S x (tc t)
  let F : Fin S.slow.count → ℝ → ℝ := fun j t => additiveSlowFactor S j q Q (wext t)
  let G : Fin S.slow.count → ℝ → ℝ := fun j w => additiveSlowPrimitive S j q Q w
  let C : ℝ := 2 * S.field.bound / S.profileRadius
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
      S.profileRadius_positive.le
  have hWextCont : Continuous wext := by
    by_cases hneg : S.sign = -1
    · have hlin : Continuous (fun t : ℝ => q + tc t * L) :=
        continuous_const.add (htcCont.mul continuous_const)
      simpa [wext, addW, hneg, q, L, p] using hlin
    · have hlin : Continuous (fun t : ℝ => p - tc t * L) :=
        continuous_const.sub (htcCont.mul continuous_const)
      simpa [wext, addW, hneg, q, L, p] using hlin
  have hWextRange : ∀ t, q ≤ wext t ∧ wext t ≤ p := by
    intro t
    exact hWrange (tc t) (htcMem t)
  have hWextPos : ∀ t, 0 < wext t := fun t => hq.trans_le (hWextRange t).1
  have hFcont : ∀ j, Continuous (F j) := by
    intro j
    apply continuous_iff_continuousAt.mpr
    intro t
    let a := additiveSlowAnchor S j q Q
    let e : ℝ := (S.slow.exponent j : ℝ)
    have ha : 0 < a := by
      dsimp [a, additiveSlowAnchor]
      split_ifs <;> assumption
    have hbase : 0 < wext t / a := div_pos (hWextPos t) ha
    have hRpow : ContinuousAt (fun u : ℝ => Real.rpow u e) (wext t / a) :=
      (rpow_analyticAt_of_pos hbase e).continuousAt
    have harg : ContinuousAt (fun s : ℝ => wext s / a) t :=
      hWextCont.continuousAt.div continuousAt_const ha.ne'
    have hcomp := ContinuousAt.comp (g := fun u : ℝ => Real.rpow u e)
      (f := fun s : ℝ => wext s / a) hRpow harg
    have hcomp' : ContinuousAt (fun s : ℝ => Real.rpow (wext s / a) e) t := by
      simpa only [Function.comp_def] using hcomp
    simpa [F, additiveSlowFactor, a, e, Real.rpow_eq_pow] using hcomp'
  have hFbounds : ∀ j t, 0 < F j t ∧ F j t ≤ Real.exp (addExpSum S.slow) := by
    intro j t
    have ht : tc t ∈ Icc (0 : ℝ) 1 := htcMem t
    have h := (additiveSlowProfiles_norm_lt M hx0 ht).2 j
    by_cases hn : S.slow.exponent j < 0
    · simpa [F, wext, additiveSlowFactor, additiveSlowAnchor, q, Q, hn] using h
    · simpa [F, wext, additiveSlowFactor, additiveSlowAnchor, q, Q, hn] using h
  let integrand : ℝ → ℝ := fun t => C * (L / wext t) *
    (∑ j : Fin S.slow.count, |addAmp x j| * F j t)
  have hintegrandNonneg : ∀ t, 0 ≤ integrand t := by
    intro t
    have hsum : 0 ≤ ∑ j : Fin S.slow.count, |addAmp x j| * F j t :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (abs_nonneg _) (hFbounds j t).1.le
    dsimp [integrand]
    exact mul_nonneg (mul_nonneg hC (div_nonneg hL.le (hWextPos t).le)) hsum
  have hintegrandCont : Continuous integrand := by
    have hsum : Continuous (fun t : ℝ =>
        ∑ j : Fin S.slow.count, |addAmp x j| * F j t) := by
      apply continuous_finset_sum
      intro j hj
      exact continuous_const.mul (hFcont j)
    have hcoef : Continuous (fun t : ℝ => C * (L / wext t)) := by
      exact continuous_const.mul (continuous_const.div hWextCont (fun t => (hWextPos t).ne'))
    have heq : integrand =
        (fun t : ℝ => C * (L / wext t)) *
          (fun t : ℝ => ∑ j : Fin S.slow.count, |addAmp x j| * F j t) := by
      funext t
      rfl
    rw [heq]
    exact hcoef.mul hsum
  let Bf : ℝ → ℝ := fun t => |addInput x| + ∫ s in (0 : ℝ)..t, integrand s
  have hB : ∀ t, HasDerivAt Bf (integrand t) t := by
    intro t
    have hderiv := (hintegrandCont.integral_hasStrictDerivAt 0 t).hasDerivAt
    simpa [Bf] using hderiv.const_add (|addInput x|)
  have hB0 : Bf 0 = |addInput x| := by simp [Bf]
  have hBnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Bf t := by
    intro t ht
    have hI : 0 ≤ ∫ s in (0 : ℝ)..t, integrand s :=
      intervalIntegral.integral_nonneg_of_forall ht.1 (fun s => hintegrandNonneg s)
    simp only [Bf]
    linarith [abs_nonneg (addInput x), hI]
  let wderiv : ℝ := if S.sign = -1 then L else -L
  have hWderiv : ∀ t, HasDerivAt (fun s : ℝ => addW S x s) wderiv t := by
    intro t
    by_cases hneg : S.sign = -1
    · have h := ((hasDerivAt_id t).mul_const L).const_add q
      simpa [wderiv, addW, hneg, q, L, p] using h
    · have h := ((hasDerivAt_id t).mul_const (-L)).const_add p
      have hfun : (fun s : ℝ => addW S x s) = (fun s => p + s * (-L)) := by
        funext s
        simp [addW, hneg, q, L, p]
        ring
      rw [hfun]
      simpa [wderiv, hneg] using h
  have horientW : orient * wderiv = L := by
    by_cases hneg : S.sign = -1 <;> simp [orient, wderiv, hneg] <;> ring
  let Pterm : Fin S.slow.count → ℝ → ℝ := fun j t =>
    |addAmp x j| * (orient *
      (G j (addW S x t) - G j (addW S x 0)))
  let P : ℝ → ℝ := fun t => C * (∑ j : Fin S.slow.count, Pterm j t)
  have hPderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P (integrand t) t := by
    intro t ht
    have hw := hWrange t ht
    have hWpos : 0 < addW S x t := hq.trans_le hw.1
    have hterm : ∀ j : Fin S.slow.count,
        HasDerivAt (Pterm j)
          (|addAmp x j| * (L * F j t / addW S x t)) t := by
      intro j
      have hFid : additiveSlowFactor S j q Q (addW S x t) = F j t := by
        simp [F, wext, htcId t ht]
      have hprim := additiveSlowPrimitive_hasDerivAt (S := S) j hq hQ hWpos
      have hcomp := hprim.comp t (hWderiv t)
      have hcomp' : HasDerivAt (fun s => G j (addW S x s))
          ((F j t / addW S x t) * wderiv) t := by
        simpa [G, hFid, Function.comp_def] using hcomp
      have hsub := hcomp'.sub_const (G j (addW S x 0))
      have hOr := hsub.const_mul orient
      have hScale := hOr.const_mul |addAmp x j|
      have hderivEq : |addAmp x j| * (orient * ((F j t / addW S x t) * wderiv)) =
          |addAmp x j| * (L * F j t / addW S x t) := by
        have hinner : orient * ((F j t / addW S x t) * wderiv) =
            L * F j t / addW S x t := by
          calc orient * ((F j t / addW S x t) * wderiv)
              = (orient * wderiv) * (F j t / addW S x t) := by ring
            _ = L * F j t / addW S x t := by rw [horientW]; ring
        exact congrArg (fun a => |addAmp x j| * a) hinner
      have hscale' := hScale.congr_deriv hderivEq
      simpa [Pterm] using hscale'
    have hsum := hasDerivAt_finset_sum_real Finset.univ Pterm
      (fun j => |addAmp x j| * (L * F j t / addW S x t)) t
      (fun j _ => hterm j)
    have hsumAlg :
        (∑ j : Fin S.slow.count, |addAmp x j| * (L * F j t / addW S x t)) =
          (L / addW S x t) *
            (∑ j : Fin S.slow.count, |addAmp x j| * F j t) := by
      calc _ = ∑ j : Fin S.slow.count,
            (L / addW S x t) * (|addAmp x j| * F j t) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
        _ = _ := by rw [Finset.mul_sum]
    have hderivEq : C *
        (∑ j : Fin S.slow.count, |addAmp x j| * (L * F j t / addW S x t)) =
          integrand t := by
      calc C * _ = C * ((L / addW S x t) *
            (∑ j : Fin S.slow.count, |addAmp x j| * F j t)) := by rw [hsumAlg]
        _ = integrand t := by
          dsimp [integrand, wext]
          rw [htcId t ht]
          ring
    have hCsum := hsum.const_mul C
    have hP' := hCsum.congr_deriv hderivEq
    simpa [P] using hP'
  have hP0 : P 0 = 0 := by simp [P, Pterm]
  have hInt : IntervalIntegrable integrand volume 0 1 :=
    hintegrandCont.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have hPderivU : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt P (integrand t) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    exact hPderiv t ht'
  have hIntEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hPderivU hInt
  have hIntEq' : (∫ t in (0 : ℝ)..1, integrand t) = P 1 := by
    simpa [hP0] using hIntEq
  have horientAbs : |orient| = 1 := by
    by_cases hneg : S.sign = -1
    · simp [orient, hneg]
    · have hpos : S.sign = 1 := by
        rcases S.sign_choice with h | h
        · exact (hneg h).elim
        · exact h
      simp [orient, hneg]
  have hprimitiveDiff : ∀ j : Fin S.slow.count,
      |G j (addW S x 1) - G j (addW S x 0)| ≤
        Real.exp (addExpSum S.slow) / |(S.slow.exponent j : ℝ)| := by
    intro j
    let e : ℝ := (S.slow.exponent j : ℝ)
    have he : e ≠ 0 := by
      dsimp [e]
      exact_mod_cast S.slow.nonzero j
    have hF1 := hFbounds j 1
    have hF0 := hFbounds j 0
    have hnum : |F j 1 - F j 0| ≤ Real.exp (addExpSum S.slow) := by
      apply abs_le.mpr
      constructor
      · linarith only [hF0.2, hF1.1]
      · linarith only [hF1.2, hF0.1]
    have hFendpoint1 : F j 1 =
        additiveSlowFactor S j q Q (addW S x 1) := by
      simp [F, wext, htcId 1 (by norm_num : (1 : ℝ) ∈ Icc 0 1)]
    have hFendpoint0 : F j 0 =
        additiveSlowFactor S j q Q (addW S x 0) := by
      simp [F, wext, htcId 0 (by norm_num : (0 : ℝ) ∈ Icc 0 1)]
    have hG1 : G j (addW S x 1) = F j 1 / e := by
      change additiveSlowPrimitive S j q Q (addW S x 1) = F j 1 / e
      rw [hFendpoint1]
      rfl
    have hG0 : G j (addW S x 0) = F j 0 / e := by
      change additiveSlowPrimitive S j q Q (addW S x 0) = F j 0 / e
      rw [hFendpoint0]
      rfl
    have hfrac : F j 1 / e - F j 0 / e = (F j 1 - F j 0) / e := by
      field_simp [he]
    rw [hG1, hG0, hfrac, abs_div]
    exact div_le_div_of_nonneg_right hnum (abs_nonneg e)
  have hchiAmp : ∀ j : Fin S.slow.count, |addAmp x j| ≤ M.amp := by
    intro j
    exact (norm_le_pi_norm (addAmp x) j).trans hχ.le
  have hsumPBound :
      (∑ j : Fin S.slow.count, Pterm j 1) ≤
        M.amp * Real.exp (addExpSum S.slow) * addExpSum S.slow := by
    calc (∑ j : Fin S.slow.count, Pterm j 1)
        ≤ ∑ j : Fin S.slow.count,
            M.amp * Real.exp (addExpSum S.slow) *
              (|(S.slow.exponent j : ℝ)| + 1 / |(S.slow.exponent j : ℝ)|) := by
          apply Finset.sum_le_sum
          intro j hj
          have hdiff := hprimitiveDiff j
          have hterm : Pterm j 1 ≤ |Pterm j 1| := le_abs_self _
          have habs : |Pterm j 1| = |addAmp x j| *
              |G j (addW S x 1) - G j (addW S x 0)| := by
            dsimp [Pterm]
            rw [abs_mul, abs_of_nonneg (abs_nonneg _), abs_mul, horientAbs, one_mul]
          have hbase : |addAmp x j| *
              |G j (addW S x 1) - G j (addW S x 0)| ≤
                |addAmp x j| *
                  (Real.exp (addExpSum S.slow) / |(S.slow.exponent j : ℝ)|) :=
            mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          have hchi : |addAmp x j| ≤ M.amp := hchiAmp j
          have hrec : 0 ≤ 1 / |(S.slow.exponent j : ℝ)| := by positivity
          have hweight : 1 / |(S.slow.exponent j : ℝ)| ≤
              |(S.slow.exponent j : ℝ)| + 1 / |(S.slow.exponent j : ℝ)| := by
            linarith [abs_nonneg (S.slow.exponent j : ℝ)]
          calc Pterm j 1 ≤ |Pterm j 1| := hterm
            _ = |addAmp x j| *
                |G j (addW S x 1) - G j (addW S x 0)| := habs
            _ ≤ |addAmp x j| *
                (Real.exp (addExpSum S.slow) / |(S.slow.exponent j : ℝ)|) := hbase
            _ ≤ M.amp * Real.exp (addExpSum S.slow) *
                (1 / |(S.slow.exponent j : ℝ)|) := by
              have h1 : |addAmp x j| *
                  (Real.exp (addExpSum S.slow) / |(S.slow.exponent j : ℝ)|) =
                    |addAmp x j| * Real.exp (addExpSum S.slow) *
                      (1 / |(S.slow.exponent j : ℝ)|) := by ring
              rw [h1]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hchi (Real.exp_pos _).le) hrec
            _ ≤ M.amp * Real.exp (addExpSum S.slow) *
                (|(S.slow.exponent j : ℝ)| +
                  1 / |(S.slow.exponent j : ℝ)|) :=
              mul_le_mul_of_nonneg_left hweight
                (mul_nonneg (le_of_lt M.amp_pos) (Real.exp_pos _).le)
      _ = M.amp * Real.exp (addExpSum S.slow) * addExpSum S.slow := by
        simp [addExpSum, Finset.mul_sum, mul_assoc]
  have hminR : min (min 1 S.profileRadius) S.stateRadius ≤ S.profileRadius :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hratioAbs : |S.field.bound / S.stateRadius| = S.field.bound / S.stateRadius :=
    abs_of_pos (div_pos S.field.bound_positive S.stateRadius_positive)
  have hbudgetDen : 0 < 1 + (S.field.bound / S.stateRadius) * addExpSum S.slow := by
    have hE := addExpSum_nonneg S.slow
    have hr : 0 ≤ S.field.bound / S.stateRadius :=
      (div_pos S.field.bound_positive S.stateRadius_positive).le
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr hE)
  have hAmpE : M.amp * Real.exp (addExpSum S.slow) * addExpSum S.slow ≤
      min (min 1 S.profileRadius) S.stateRadius * addExpSum S.slow /
        (16 * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow)) := by
    have hmul := mul_le_mul_of_nonneg_right M.amp_le
      (mul_nonneg (Real.exp_pos (addExpSum S.slow)).le (addExpSum_nonneg S.slow))
    calc M.amp * Real.exp (addExpSum S.slow) * addExpSum S.slow
        ≤ (addBudget (additiveARoomData S) *
            min (min 1 S.profileRadius) S.stateRadius) *
              (Real.exp (addExpSum S.slow) * addExpSum S.slow) := by
          convert hmul using 1 <;> ring
      _ = _ := by
        unfold addBudget
        rw [show addExpSum (additiveARoomData S).slow = addExpSum S.slow by rfl]
        rw [show |(additiveARoomData S).boundRatio| = S.field.bound / S.stateRadius by
          simp [additiveARoomData, hratioAbs]]
        field_simp [ne_of_gt (Real.exp_pos (addExpSum S.slow)), ne_of_gt hbudgetDen]
  have hCbudget : C *
      (M.amp * Real.exp (addExpSum S.slow) * addExpSum S.slow) ≤ S.stateRadius / 8 := by
    have hmid :
        C * (min (min 1 S.profileRadius) S.stateRadius * addExpSum S.slow /
          (16 * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow))) ≤
        C * (S.profileRadius * addExpSum S.slow /
          (16 * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply div_le_div_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right hminR (addExpSum_nonneg S.slow)
      · positivity
    have hnum : S.field.bound * addExpSum S.slow ≤
        S.stateRadius * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow) := by
      calc S.field.bound * addExpSum S.slow ≤
            S.field.bound * addExpSum S.slow + S.stateRadius := by
              linarith [S.stateRadius_positive]
        _ = S.stateRadius * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow) := by
              field_simp [ne_of_gt S.stateRadius_positive]
              ring
    calc C * (M.amp * Real.exp (addExpSum S.slow) * addExpSum S.slow)
        ≤ C * (min (min 1 S.profileRadius) S.stateRadius * addExpSum S.slow /
          (16 * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow))) :=
          mul_le_mul_of_nonneg_left hAmpE hC
      _ ≤ C * (S.profileRadius * addExpSum S.slow /
          (16 * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow))) := hmid
      _ = S.field.bound * addExpSum S.slow /
          (8 * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow)) := by
            dsimp [C]
            field_simp [ne_of_gt S.profileRadius_positive, ne_of_gt hbudgetDen]
            ring
      _ ≤ S.stateRadius / 8 := by
        have hdpos : 0 < 8 *
            (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow) :=
          mul_pos (by norm_num) hbudgetDen
        calc S.field.bound * addExpSum S.slow /
              (8 * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow))
            ≤ (S.stateRadius *
                (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow)) /
              (8 * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow)) :=
                div_le_div_of_nonneg_right hnum hdpos.le
          _ = S.stateRadius / 8 := by
            have hcancel :
                (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow) /
                    (8 * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow)) =
                  (1 : ℝ) / 8 := by
              rw [div_eq_iff (ne_of_gt hdpos)]
              ring
            calc S.stateRadius *
                  (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow) /
                    (8 * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow))
                = S.stateRadius *
                    ((1 + (S.field.bound / S.stateRadius) * addExpSum S.slow) /
                      (8 * (1 + (S.field.bound / S.stateRadius) * addExpSum S.slow))) := by ring
              _ = S.stateRadius * (1 / 8) := by rw [hcancel]
              _ = S.stateRadius / 8 := by ring
  have hP1Bound : P 1 ≤ S.stateRadius / 8 := by
    have hsum := hsumPBound
    calc P 1 = C * (∑ j : Fin S.slow.count, Pterm j 1) := by simp [P]
      _ ≤ C * (M.amp * Real.exp (addExpSum S.slow) * addExpSum S.slow) :=
        mul_le_mul_of_nonneg_left hsum hC
      _ ≤ S.stateRadius / 8 := hCbudget
  have hIup : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, integrand s) ≤ (∫ s in (0 : ℝ)..1, integrand s) := by
    intro t ht
    apply intervalIntegral.integral_mono_interval (a := (0 : ℝ)) (b := t)
      (c := (0 : ℝ)) (d := (1 : ℝ))
    · exact le_rfl
    · exact ht.1
    · exact ht.2
    · exact ae_of_all _ (fun s => hintegrandNonneg s)
    · exact hInt
  have hBcap : ∀ t ∈ Icc (0 : ℝ) 1, Bf t ≤ |addInput x| + S.stateRadius / 8 := by
    intro t ht
    calc Bf t = |addInput x| + ∫ s in (0 : ℝ)..t, integrand s := rfl
      _ ≤ |addInput x| + ∫ s in (0 : ℝ)..1, integrand s := by
        linarith [hIup t ht]
      _ ≤ |addInput x| + S.stateRadius / 8 := by
        calc |addInput x| + ∫ s in (0 : ℝ)..1, integrand s
            = |addInput x| + P 1 := by rw [hIntEq']
          _ ≤ |addInput x| + S.stateRadius / 8 := by linarith [hP1Bound]
  have hκ : 0 < S.stateRadius / 8 := div_pos S.stateRadius_positive (by norm_num)
  have hhalfLt : S.stateRadius / 2 < S.stateRadius := half_lt_self S.stateRadius_positive
  have hcap : ∀ t ∈ Icc (0 : ℝ) 1, Bf t + S.stateRadius / 8 ≤ S.stateRadius / 2 := by
    intro t ht
    have hb := hBcap t ht
    linarith [hinputSmall]
  have h0 : |y 0| ≤ Bf 0 := by
    simpa [hy0, hB0]
  have hprofileSum : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)‖ ≤
        ∑ j : Fin S.slow.count, |addAmp x j| * F j t := by
    intro t ht
    have hsum0 : 0 ≤ ∑ j : Fin S.slow.count, |addAmp x j| * F j t :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hFbounds j t).1.le
    apply (pi_norm_le_iff_of_nonneg hsum0).2
    intro j
    have hfactor : Real.rpow
        (if S.slow.exponent j < 0 then addW S x t / addInner x
          else addW S x t / addOuter x) (S.slow.exponent j : ℝ) = F j t := by
      by_cases hn : S.slow.exponent j < 0
      · simp [F, wext, additiveSlowFactor, additiveSlowAnchor, q, Q,
          htcId t ht, hn]
      · simp [F, wext, additiveSlowFactor, additiveSlowAnchor, q, Q,
          htcId t ht, hn]
    have hcoord :
        ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x) j‖ =
          |addAmp x j| * F j t := by
      have hfactorPos : 0 < Real.rpow
          (if S.slow.exponent j < 0 then addW S x t / addInner x
            else addW S x t / addOuter x) (S.slow.exponent j : ℝ) := by
        simpa only [hfactor] using (hFbounds j t).1
      change ‖addAmp x j * Real.rpow
        (if S.slow.exponent j < 0 then addW S x t / addInner x
          else addW S x t / addOuter x) (S.slow.exponent j : ℝ)‖ = _
      calc ‖addAmp x j * Real.rpow
            (if S.slow.exponent j < 0 then addW S x t / addInner x
              else addW S x t / addOuter x) (S.slow.exponent j : ℝ)‖
          = ‖addAmp x j‖ * ‖Real.rpow
              (if S.slow.exponent j < 0 then addW S x t / addInner x
                else addW S x t / addOuter x) (S.slow.exponent j : ℝ)‖ := norm_mul _ _
        _ = |addAmp x j| * Real.rpow
              (if S.slow.exponent j < 0 then addW S x t / addInner x
                else addW S x t / addOuter x) (S.slow.exponent j : ℝ) := by
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hfactorPos]
        _ = |addAmp x j| * F j t := by rw [hfactor]
    rw [hcoord]
    exact Finset.single_le_sum
      (f := fun k : Fin S.slow.count => |addAmp x k| * F k t)
      (fun k _ => mul_nonneg (abs_nonneg _) (hFbounds k t).1.le)
      (Finset.mem_univ j)
  have hforce : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, |v| < S.stateRadius →
      |(-S.sign) * L * S.field.realValue (addArg S x t v) / addW S x t| ≤ integrand t := by
    intro t ht v hv
    have hw := hWrange t ht
    have hWpos : 0 < addW S x t := hq.trans_le hw.1
    have hprofile := additiveSlowProfiles_norm_lt (M := M) (x := x) hx0 ht
    have hSch := additiveSchwarz_bound
      (slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x))
      v (addParam x) hprofile.1 hv hηsmall
    have hSch' : |S.field.realValue (addArg S x t v)| ≤
        C * ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)‖ := by
      simpa [C, addArg] using hSch
    have hforceEq :
        |(-S.sign) * L * S.field.realValue (addArg S x t v) / addW S x t| =
          (L / addW S x t) * |S.field.realValue (addArg S x t v)| := by
      rw [abs_div, abs_mul, abs_mul, abs_neg, hsignAbs, abs_of_pos hL, abs_of_pos hWpos]
      ring
    have hcoef : 0 ≤ L / addW S x t := div_nonneg hL.le hWpos.le
    calc |(-S.sign) * L * S.field.realValue (addArg S x t v) / addW S x t|
        = (L / addW S x t) *
            |S.field.realValue (addArg S x t v)| := hforceEq
      _ ≤ (L / addW S x t) *
            (C * ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)‖) :=
          mul_le_mul_of_nonneg_left hSch' hcoef
      _ ≤ (L / addW S x t) *
            (C * (∑ j : Fin S.slow.count, |addAmp x j| * F j t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hprofileSum t ht) hC) hcoef
      _ = integrand t := by
        dsimp [integrand]
        rw [show wext t = addW S x t by simp [wext, htcId t ht]]
        ring
  have hvariation : |addInput x| + S.stateRadius / 8 ≤ S.stateRadius / 4 := by
    linarith [hinputSmall]
  have hforceDamp : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ 1 + δ * q / addW S x t := by
    intro t ht
    have hw := hWrange t (Ico_subset_Icc_self ht)
    have hWpos : 0 < addW S x t := hq.trans_le hw.1
    have hqW : q / addW S x t ≤ 1 := (div_le_iff₀ hWpos).2 (by linarith [hw.1])
    have hδW : |δ * q / addW S x t| ≤ |δ| := by
      calc |δ * q / addW S x t| = |δ| * (q / addW S x t) := by
            rw [abs_div, abs_mul, abs_of_pos hq, abs_of_pos hWpos]
            ring
        _ ≤ |δ| := mul_le_of_le_one_right (abs_nonneg δ) hqW
    have hδsmall : |δ| < 1 / 4 := hδ14
    have hbound : |δ * q / addW S x t| < 1 / 4 := hδW.trans_lt hδsmall
    have := (abs_lt.mp hbound).1
    linarith
  have hbarrier := abs_le_of_barrier (y := y)
    (y' := fun t => g t (y t)) (Bf := Bf) (Bf' := integrand)
    (b := 1) (cap := S.stateRadius / 2) (κ := S.stateRadius / 8)
    zero_le_one hκ hy hB hBnn hcap h0
    (fun t ht hypos hylt => by
      have hytHalf : |y t| ≤ S.stateRadius / 2 := by
        rw [abs_of_pos hypos]
        linarith
      have hyt : |y t| < S.stateRadius := by
        rw [abs_of_pos hypos]
        exact hylt.trans hhalfLt
      have hforce' := hforce t (Ico_subset_Icc_self ht) (y t) hyt
      have hdamp := hforceDamp t ht
      have hgy : g t (y t) = addField S x t (y t) := by
        change addField S x (tc t) (cl (y t)) = addField S x t (y t)
        rw [htcId t (Ico_subset_Icc_self ht)]
        rw [hclId (y t) hytHalf]
      have hdecomp := additiveRoom_field_decompose (S := S) x t (y t) L q
        hLdef hqdef hss
      have hla : 0 ≤ L * (1 + δ * q / addW S x t) := mul_nonneg hL.le hdamp
      have hdampterm : -L * (1 + δ * q / addW S x t) * y t ≤ 0 := by
        calc -L * (1 + δ * q / addW S x t) * y t =
              -(L * (1 + δ * q / addW S x t) * y t) := by ring
          _ ≤ 0 := neg_nonpos.mpr (mul_nonneg hla (le_of_lt hypos))
      have hforceterm :
          (-S.sign) * L * S.field.realValue (addArg S x t (y t)) / addW S x t ≤ integrand t :=
        (le_abs_self _).trans hforce'
      rw [hgy, hdecomp]
      linarith)
    (fun t ht hyneg hylow => by
      have hytHalf : |y t| ≤ S.stateRadius / 2 := by
        rw [abs_of_neg hyneg]
        linarith
      have hyt : |y t| < S.stateRadius := by
        rw [abs_of_neg hyneg]
        have : -y t < S.stateRadius / 2 := by linarith
        exact this.trans hhalfLt
      have hforce' := hforce t (Ico_subset_Icc_self ht) (y t) hyt
      have hdamp := hforceDamp t ht
      have hgy : g t (y t) = addField S x t (y t) := by
        change addField S x (tc t) (cl (y t)) = addField S x t (y t)
        rw [htcId t (Ico_subset_Icc_self ht)]
        rw [hclId (y t) hytHalf]
      have hdecomp := additiveRoom_field_decompose (S := S) x t (y t) L q
        hLdef hqdef hss
      have hla : 0 ≤ L * (1 + δ * q / addW S x t) := mul_nonneg hL.le hdamp
      have hdampterm : L * (1 + δ * q / addW S x t) * y t ≤ 0 := by
        exact mul_nonpos_of_nonneg_of_nonpos hla (le_of_lt hyneg)
      have hforceterm :
          -((-S.sign) * L * S.field.realValue (addArg S x t (y t)) / addW S x t) ≤ integrand t :=
        (neg_le_abs _).trans hforce'
      rw [hgy, hdecomp]
      linarith)
  refine ⟨y, hy0, ?_⟩
  intro t ht
  have hbt := hbarrier t ht
  have hdisp : |y t| ≤ S.stateRadius / 4 := by
    calc |y t| ≤ Bf t := hbt
      _ ≤ |addInput x| + S.stateRadius / 8 := hBcap t ht
      _ ≤ S.stateRadius / 4 := hvariation
  have hycl : |y t| ≤ S.stateRadius / 2 := by linarith
  have hgy : g t (y t) = addField S x t (y t) := by
    change addField S x (tc t) (cl (y t)) = addField S x t (y t)
    rw [htcId t ht]
    rw [hclId (y t) hycl]
  refine ⟨?_, hdisp⟩
  rw [← hgy]
  exact hy t ht

end Hilbert16.BoxKernels
