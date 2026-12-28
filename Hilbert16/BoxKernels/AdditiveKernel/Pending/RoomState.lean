import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Endpoint
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Pending.OuterEndSpec
import Hilbert16.BoxKernels.AdditiveKernel.Room
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set

private theorem addRoom_exists_action_root {q Q δ : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hδ : |δ| < 1 / 4) : ∃ p, q < p ∧ action q δ p = Q := by
  have hq2Q : q ≤ 2 * Q := by nlinarith
  have hdiv : ContinuousOn (fun w : ℝ => w / q) (Icc q (2 * Q)) :=
    continuousOn_id.div_const q
  have hdiv_ne : ∀ w ∈ Icc q (2 * Q), w / q ≠ 0 := by
    intro w hw
    exact ne_of_gt (div_pos (lt_of_lt_of_le hq hw.1) hq)
  have hlog : ContinuousOn (fun w : ℝ => Real.log (w / q)) (Icc q (2 * Q)) :=
    Real.continuousOn_log.comp hdiv (by
      intro w hw
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact hdiv_ne w hw)
  let f : ℝ → ℝ := action q δ
  have hf : ContinuousOn f (Icc q (2 * Q)) := by
    change ContinuousOn (fun w : ℝ => w + δ * q * Real.log (w / q)) (Icc q (2 * Q))
    exact continuousOn_id.add (continuousOn_const.mul hlog)
  have hleft : f q = q := by
    simp [f, action, hq.ne']
  let r : ℝ := 2 * Q / q
  have hQ : 0 < Q := lt_trans hq hqQ
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hr1 : 1 ≤ r := by
    dsimp [r]
    rw [le_div_iff₀ hq]
    nlinarith
  have hlog_le : Real.log r ≤ r - 1 := by
    have h := Real.add_one_le_exp (Real.log r)
    rw [Real.exp_log hr] at h
    linarith
  have hqlog : q * Real.log r ≤ 2 * Q - q := by
    calc
      q * Real.log r ≤ q * (r - 1) := mul_le_mul_of_nonneg_left hlog_le hq.le
      _ = 2 * Q - q := by
        dsimp [r]
        field_simp [ne_of_gt hq]
  have hδlo : -(1 / 4 : ℝ) ≤ δ := (abs_lt.mp hδ).1.le
  have hterm : -(1 / 4 : ℝ) * (q * Real.log r) ≤ δ * (q * Real.log r) :=
    mul_le_mul_of_nonneg_right hδlo (mul_nonneg hq.le (Real.log_nonneg hr1))
  have hright : Q ≤ action q δ (2 * Q) := by
    have hbase : Q ≤ 2 * Q - (1 / 4 : ℝ) * (2 * Q - q) := by nlinarith [hq]
    have hnext : 2 * Q - (1 / 4 : ℝ) * (2 * Q - q) ≤
        2 * Q - (1 / 4 : ℝ) * (q * Real.log r) := by nlinarith [hqlog]
    have hlast : 2 * Q - (1 / 4 : ℝ) * (q * Real.log r) ≤
        2 * Q + δ * q * Real.log r := by nlinarith [hterm]
    change Q ≤ 2 * Q + δ * q * Real.log (2 * Q / q)
    simpa [r] using hbase.trans (hnext.trans hlast)
  let g : ℝ → ℝ := action q δ
  have hright' : Q ≤ g (2 * Q) := by simpa [g] using hright
  have hmem : Q ∈ Icc (f q) (f (2 * Q)) := by
    constructor
    · rw [hleft]
      exact hqQ.le
    · simpa [g, f] using hright'
  obtain ⟨p, hp, hfp⟩ := intermediate_value_Icc hq2Q hf hmem
  have hpq : q < p := by
    by_contra hnot
    have hp_eq : p = q := le_antisymm (le_of_not_gt hnot) hp.1
    rw [hp_eq, hleft] at hfp
    linarith
  exact ⟨p, hpq, by simpa [f] using hfp⟩

private theorem addRoom_outerEnd_bounds {q Q δ : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hδ : |δ| < 1 / 4) :
    q < outerEnd q Q δ ∧ 3 * outerEnd q Q δ ≤ 4 * Q := by
  classical
  obtain ⟨r, hrq, hact⟩ := addRoom_exists_action_root hq hqQ hδ
  let hroot : ∃ p, q < p ∧ action q δ p = Q := ⟨r, hrq, hact⟩
  unfold outerEnd
  rw [dif_pos hroot]
  let p := Classical.choose hroot
  have hpq : q < p := by simpa [p] using (Classical.choose_spec hroot).1
  have hactp : action q δ p = Q := by simpa [p] using (Classical.choose_spec hroot).2
  refine ⟨hpq, ?_⟩
  have hratio : 1 ≤ p / q := by
    rw [le_div_iff₀ hq]
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log (p / q) :=
    Real.log_nonneg hratio
  have hlog_le : Real.log (p / q) ≤ p / q - 1 := by
    have h := Real.add_one_le_exp (Real.log (p / q))
    rw [Real.exp_log (div_pos (lt_trans hq hpq) hq)] at h
    linarith
  have hqlog : q * Real.log (p / q) ≤ p - q := by
    calc
      q * Real.log (p / q) ≤ q * (p / q - 1) :=
            mul_le_mul_of_nonneg_left hlog_le hq.le
      _ = p - q := by
        field_simp [ne_of_gt hq]
  have hactp' : p + δ * q * Real.log (p / q) = Q := by
    simpa [action] using hactp
  have hδlo : -(1 / 4 : ℝ) ≤ δ := (abs_lt.mp hδ).1.le
  have hterm : -(1 / 4 : ℝ) * (q * Real.log (p / q)) ≤
      δ * (q * Real.log (p / q)) :=
    mul_le_mul_of_nonneg_right hδlo (mul_nonneg hq.le hlog_nonneg)
  have hQlower : p - (1 / 4 : ℝ) * (p - q) ≤ Q := by
    have h1 : p - (1 / 4 : ℝ) * (p - q) ≤ p - (1 / 4 : ℝ) *
        (q * Real.log (p / q)) := by nlinarith [hqlog]
    have h2 : p - (1 / 4 : ℝ) * (q * Real.log (p / q)) ≤ Q := by
      nlinarith [hterm, hactp']
    exact h1.trans h2
  nlinarith [hq, hQlower]

private theorem addRoom_addW_bounds {S : AdditiveASpec} (M : AddRoom S) {x : APoint S}
    (hx : x ∈ M.domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    addInner x ≤ addW S x t ∧ addW S x t ≤ addEnd S x := by
  obtain ⟨hq, hqQ, hδ⟩ := M.domain_triple hx
  have hq' : 0 < addInner x := by simpa [addTriple] using hq
  have hqQ' : addInner x < addOuter x := by simpa [addTriple] using hqQ
  have hδ' : |addDelta x| < 1 / 4 := by simpa [addTriple] using hδ
  have hpq : addInner x < addEnd S x := by
    simpa [addEnd, addTriple] using addRoom_outerEnd_bounds hq' hqQ' hδ' |>.1
  rcases S.sign_choice with hs | hs
  · simp only [addW, if_pos hs]
    constructor
    · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hpq.le)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hpq.le)]
  · have hs' : S.sign ≠ -1 := by rw [hs]; norm_num
    simp only [addW, if_neg hs']
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hpq.le)]
    · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hpq.le)]

private theorem addRoom_addExp_abs_le (L : SlowProfileList) (j : Fin L.count) :
    |(L.exponent j : ℝ)| ≤ addExpSum L := by
  unfold addExpSum
  calc
    |(L.exponent j : ℝ)| ≤ |(L.exponent j : ℝ)| + 1 / |(L.exponent j : ℝ)| :=
      le_add_of_nonneg_right (by positivity)
    _ ≤ ∑ i : Fin L.count,
        (|(L.exponent i : ℝ)| + 1 / |(L.exponent i : ℝ)|) :=
      Finset.single_le_sum
        (f := fun i : Fin L.count => |(L.exponent i : ℝ)| + 1 / |(L.exponent i : ℝ)|)
        (fun i _ => by positivity) (Finset.mem_univ j)

private theorem addRoom_four_thirds_le_exp_one : (4 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  norm_num at h ⊢
  linarith

private theorem addRoom_slowFactor_le (L : SlowProfileList) (j : Fin L.count)
    {q Q w : ℝ} (hq : 0 < q) (hQ : 0 < Q) (hwq : q ≤ w)
    (hwQ : w / Q ≤ 4 / 3) :
    Real.rpow (if L.exponent j < 0 then w / q else w / Q) (L.exponent j : ℝ) ≤
      Real.exp (addExpSum L) := by
  have hE : 0 ≤ addExpSum L := addExpSum_nonneg L
  by_cases hj : L.exponent j < 0
  · have hbase : 1 ≤ w / q := by
      rw [le_div_iff₀ hq]
      nlinarith
    have hjR : (L.exponent j : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt hj)
    rw [if_pos hj]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hbase hjR).trans
      (Real.one_le_exp hE)
  · have he : 0 ≤ (L.exponent j : ℝ) := by exact_mod_cast (le_of_not_gt hj)
    have hwpos : 0 < w := lt_of_lt_of_le hq hwq
    have hbase : 0 ≤ w / Q := div_nonneg hwpos.le hQ.le
    rw [if_neg hj]
    calc
      Real.rpow (w / Q) (L.exponent j : ℝ) ≤ Real.rpow (4 / 3) (L.exponent j : ℝ) :=
        Real.rpow_le_rpow hbase hwQ he
      _ ≤ Real.rpow (Real.exp 1) (L.exponent j : ℝ) :=
        Real.rpow_le_rpow (by norm_num) addRoom_four_thirds_le_exp_one he
      _ = Real.exp (L.exponent j : ℝ) := Real.exp_one_rpow _
      _ ≤ Real.exp (addExpSum L) := Real.exp_le_exp.mpr
        ((le_abs_self _).trans (addRoom_addExp_abs_le L j))

private theorem addRoom_slowProfiles_norm_le (L : SlowProfileList) {q Q w : ℝ}
    (hq : 0 < q) (hQ : 0 < Q) (hwq : q ≤ w) (hwQ : w / Q ≤ 4 / 3)
    (χ : Space L.count) :
    ‖slowProfiles L q Q w χ‖ ≤ ‖χ‖ * Real.exp (addExpSum L) := by
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (norm_nonneg χ) (Real.exp_nonneg _))).mpr
  intro j
  have hfactor := addRoom_slowFactor_le L j hq hQ hwq hwQ
  have hfactor_nonneg : 0 ≤ Real.rpow
      (if L.exponent j < 0 then w / q else w / Q) (L.exponent j : ℝ) := by
    by_cases hj : L.exponent j < 0
    · simp only [if_pos hj]
      exact Real.rpow_nonneg (div_nonneg (le_trans hq.le hwq) hq.le) _
    · simp only [if_neg hj]
      exact Real.rpow_nonneg (div_nonneg (le_trans hq.le hwq) hQ.le) _
  have hχj : ‖χ j‖ ≤ ‖χ‖ := norm_le_pi_norm χ j
  simp only [slowProfiles]
  calc
    ‖χ j * Real.rpow (if L.exponent j < 0 then w / q else w / Q)
        (L.exponent j : ℝ)‖ = ‖χ j‖ * Real.rpow
          (if L.exponent j < 0 then w / q else w / Q) (L.exponent j : ℝ) := by
            simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hfactor_nonneg]
    _ ≤ ‖χ j‖ * Real.exp (addExpSum L) :=
      mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)
    _ ≤ ‖χ‖ * Real.exp (addExpSum L) :=
      mul_le_mul_of_nonneg_right hχj (Real.exp_nonneg _)

private theorem addRoom_complexify_sub {n : ℕ} (x y : Space n) :
    complexify x - complexify y = complexify (x - y) := by
  ext j
  simp [complexify]

private theorem addRoom_norm_complexify {n : ℕ} (x : Space n) :
    ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

private theorem addRoom_complexify_append {m n : ℕ} (A : Space m) (B : Space n) :
    complexify (Fin.append A B) = Fin.append (complexify A) (complexify B) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [complexify, Fin.append_left, Fin.append_right]

private theorem addRoom_amp_exp_le {S : AdditiveASpec} (M : AddRoom S) :
    M.amp * Real.exp (addExpSum S.slow) ≤
      min (min 1 S.profileRadius) S.stateRadius / 16 := by
  have hE : 0 ≤ addExpSum S.slow := addExpSum_nonneg S.slow
  have hfactor : 1 ≤ 1 + |(additiveARoomData S).boundRatio| * addExpSum S.slow := by
    have hnonneg : 0 ≤ |(additiveARoomData S).boundRatio| * addExpSum S.slow :=
      mul_nonneg (abs_nonneg _) hE
    linarith
  have hden : 16 * Real.exp (addExpSum S.slow) ≤
      16 * Real.exp (addExpSum S.slow) *
        (1 + |(additiveARoomData S).boundRatio| * addExpSum S.slow) := by
    calc
      16 * Real.exp (addExpSum S.slow) =
          16 * Real.exp (addExpSum S.slow) * 1 := by ring
      _ ≤ 16 * Real.exp (addExpSum S.slow) *
            (1 + |(additiveARoomData S).boundRatio| * addExpSum S.slow) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
  have hbudget : addBudget (additiveARoomData S) ≤
      1 / (16 * Real.exp (addExpSum S.slow)) := by
    unfold addBudget
    change 1 / (16 * Real.exp (addExpSum S.slow) *
        (1 + |(additiveARoomData S).boundRatio| * addExpSum S.slow)) ≤
      1 / (16 * Real.exp (addExpSum S.slow))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul] using hden
  have hm_pos : 0 < min (min 1 S.profileRadius) S.stateRadius :=
    lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive
  have hm_nonneg : 0 ≤ min (min 1 S.profileRadius) S.stateRadius := hm_pos.le
  have hamp : M.amp ≤
      (1 / (16 * Real.exp (addExpSum S.slow))) *
        min (min 1 S.profileRadius) S.stateRadius := by
    calc
      M.amp ≤ addBudget (additiveARoomData S) *
          min (min 1 S.profileRadius) S.stateRadius := M.amp_le
      _ ≤ (1 / (16 * Real.exp (addExpSum S.slow))) *
          min (min 1 S.profileRadius) S.stateRadius :=
        mul_le_mul_of_nonneg_right hbudget hm_nonneg
  calc
    M.amp * Real.exp (addExpSum S.slow) ≤
        ((1 / (16 * Real.exp (addExpSum S.slow))) *
          min (min 1 S.profileRadius) S.stateRadius) * Real.exp (addExpSum S.slow) :=
      mul_le_mul_of_nonneg_right hamp (Real.exp_nonneg _)
    _ = min (min 1 S.profileRadius) S.stateRadius / 16 := by
      field_simp

/- Proof sketch. Write `q = addInner x`, `Q = addOuter x`, `p = addEnd S x`. By
`AddRoom.domain_triple` and `outerEnd_spec`: `0 < q < p` and `3 p ≤ 4 Q`. For `t ∈ [0,1]`,
`addW S x t ∈ [q, p]` in both sign cases (unfold `addW`, split on `S.sign = -1`), so it is
positive. Each slow profile is `χ_j * (w/q)^{e_j}` with `e_j < 0`, `w ≥ q` (rpow of a base `≥ 1`
with negative exponent is `≤ 1`), or `χ_j * (w/Q)^{e_j}` with `e_j > 0`, `w/Q ≤ 4/3`; in both
cases `|·| ≤ |χ_j| * exp (addExpSum S.slow)` (`Real.rpow_le_rpow_left_iff`, `4/3 ≤ exp 1`,
`|e_j| ≤ addExpSum`). With `‖χ‖ < amp` and `amp * exp E ≤ min 1 R_p / 16` (`amp_le`,
`addBudget`), the profile block has norm `< R_p`. Then `S.larger_room` with
`complexify_append` (ScalarSubdivision/RealProfileNormalization.lean), `norm_complexify`,
`|v| < R_s` and `‖η - c‖ < pSlack < R_par` gives the field-domain clause. -/
/-- Admitted points, normalized times in `[0, 1]` and states in the state disk
lie in the state domain of the field. -/
theorem AddRoom.stateDomain_mem {S : AdditiveASpec} (M : AddRoom S) {x : APoint S}
    (hx : x ∈ M.domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : ℝ} (hv : |v| < S.stateRadius) :
    (x, t, v) ∈ addStateDomain S := by
  have hxin : x ∈ M.domain := hx
  have htriple := M.domain_triple hxin
  have htripleFacts := htriple
  change 0 < addInner x ∧ addInner x < addOuter x ∧ |addDelta x| < 1 / 4 at htripleFacts
  obtain ⟨hq, hqQ, hδ⟩ := htripleFacts
  have hw := addRoom_addW_bounds M hxin ht
  have hwpos : 0 < addW S x t := lt_of_lt_of_le hq hw.1
  have hQpos : 0 < addOuter x := lt_trans hq hqQ
  have hp4 := addRoom_outerEnd_bounds hq hqQ hδ
  have hp4' : 3 * addEnd S x ≤ 4 * addOuter x := by
    simpa [addEnd, addTriple] using hp4.2
  have hpRatio : addEnd S x / addOuter x ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hQpos (by norm_num)]
    nlinarith [hp4']
  have hwRatio : addW S x t / addOuter x ≤ 4 / 3 := by
    apply (div_le_iff₀ hQpos).2
    exact le_trans hw.2 ((div_le_iff₀ hQpos).1 hpRatio)
  change M.thr < addInner x ∧ 4 * addInner x < addOuter x ∧
      |addDelta x| < M.amp ∧ ‖addAmp x‖ < M.amp ∧ |addInput x| < M.amp ∧
      ‖addParam x - S.parameterCenter‖ < M.pSlack at hx
  rcases hx with ⟨_, _, _, hamp, _, hparam⟩
  have hprofile :
      ‖complexify (slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x))‖ <
        S.profileRadius := by
    rw [addRoom_norm_complexify]
    calc
      ‖slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)‖ ≤
          ‖addAmp x‖ * Real.exp (addExpSum S.slow) :=
        addRoom_slowProfiles_norm_le S.slow hq hQpos hw.1 hwRatio (addAmp x)
      _ < M.amp * Real.exp (addExpSum S.slow) :=
        mul_lt_mul_of_pos_right hamp (Real.exp_pos _)
      _ ≤ min (min 1 S.profileRadius) S.stateRadius / 16 := addRoom_amp_exp_le M
      _ ≤ S.profileRadius / 16 := by
        apply div_le_div_of_nonneg_right ?_ (by norm_num)
        exact (min_le_left _ _).trans (min_le_right _ _)
      _ < S.profileRadius := by nlinarith [S.profileRadius_positive]
  have hstate : ‖(v : ℂ)‖ < S.stateRadius := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hv
  have hparameter :
      ‖complexify (addParam x) - complexify S.parameterCenter‖ < S.parameterRadius := by
    rw [addRoom_complexify_sub, addRoom_norm_complexify]
    exact hparam.trans M.pSlack_small
  have hfield := S.larger_room
    (complexify (slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)))
    (v : ℂ) (complexify (addParam x)) hprofile hstate hparameter
  change addTriple S x ∈ endTriples ∧ 0 < addW S x t ∧
      complexify (addArg S x t v) ∈ S.field.domain
  refine ⟨htriple, hwpos, ?_⟩
  have harg : complexify (addArg S x t v) =
      Fin.append
        (Fin.append
          (complexify (slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x)))
          (fun _ : Fin 1 => (v : ℂ)))
        (complexify (addParam x)) := by
    change complexify
        (Fin.append
          (Fin.append
            (slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x))
            (fun _ : Fin 1 => v))
          (addParam x)) = _
    rw [addRoom_complexify_append, addRoom_complexify_append]
    have hvblock : complexify (fun _ : Fin 1 => v) = (fun _ : Fin 1 => (v : ℂ)) := by
      funext i
      rfl
    rw [hvblock]
  rw [harg]
  exact hfield

end Hilbert16.BoxKernels
