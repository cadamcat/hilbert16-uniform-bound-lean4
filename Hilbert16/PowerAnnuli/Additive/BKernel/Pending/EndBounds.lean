import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerAdmitCert
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
/-!
# The outer endpoint and the action on an admitted box
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `M.thr_large` and `x ∈ M.domain` (first conjunct of `admitBox`) give
`max 1 (2 (1 + M)) < thr < q`. `|δ| < amp` (third conjunct) and
`amp ≤ addBBudget D * min (min 1 R_p) R_s ≤ 1/64` (`addBBudget ≤ 1/64` since `exp ≥ 1`,
`1 + |·| ≥ 1`; `min (min 1 _) _ ≤ 1`) give `|δ| < 1/32`. `certOuterEndpoint_spec` gives
`q < p` and `A(p) = Q`. For `w ∈ [q, p]`: `0 ≤ log (w/q) ≤ (w - q)/q` gives
`A(w) - q = (w - q) + δ q log (w/q) ≥ (1 - |δ|)(w - q)`; `Q - A(w) = A(p) - A(w) =
(p - w) + δ q log (p/w)` with `0 ≤ q log (p/w) ≤ q (p - w)/w ≤ p - w`. Then `Q = A(p)` gives
`3p ≤ 4Q ≤ 5p`. -/
private theorem action_perturbation_bound {q δ w : ℝ} (hq : 0 < q) (hqw : q ≤ w) :
    |action q δ w - w| ≤ |δ| * (w - q) := by
  have hw : 0 < w := lt_of_lt_of_le hq hqw
  have hwq : 1 ≤ w / q := by
    rw [le_div_iff₀ hq]
    simpa using hqw
  have hlog0 : 0 ≤ Real.log (w / q) := Real.log_nonneg hwq
  have hlogle : Real.log (w / q) ≤ w / q - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hw hq)
  have hqlog : q * Real.log (w / q) ≤ w - q := by
    have hmul := mul_le_mul_of_nonneg_left hlogle hq.le
    have heq : q * (w / q - 1) = w - q := by
      field_simp [hq.ne']
    linarith
  have hqlog0 : 0 ≤ q * Real.log (w / q) := mul_nonneg hq.le hlog0
  have hform : action q δ w - w = δ * (q * Real.log (w / q)) := by
    simp [action]
    ring
  rw [hform, abs_mul, abs_of_nonneg hqlog0]
  exact mul_le_mul_of_nonneg_left hqlog (abs_nonneg δ)

/-- On an admitted box the inner clock is above the threshold bound, `|δ| < 1/32`,
the outer endpoint lies above the inner clock and solves the action equation,
`3p ≤ 4Q ≤ 5p`, and the action grows at rate at least `3/4` from both ends.
Source: 06-additive.tex:64-70,83-86,139-143. -/
theorem AddBRoom.end_bounds {S : AdditiveBSpec} (M : AddBRoom S) {x : Space (bDim S)}
    (hx : x ∈ M.domain) :
    2 * (1 + addBPowerMass (additiveBRoomData S)) < addBInner S x ∧
      1 < addBInner S x ∧
      |addBDelta S x| < 1 / 32 ∧
      addBInner S x < addBEnd S x ∧
      action (addBInner S x) (addBDelta S x) (addBEnd S x) = addBOuter S x ∧
      3 * addBEnd S x ≤ 4 * addBOuter S x ∧ 4 * addBOuter S x ≤ 5 * addBEnd S x ∧
      ∀ w ∈ Icc (addBInner S x) (addBEnd S x),
        3 / 4 * (w - addBInner S x) ≤
            action (addBInner S x) (addBDelta S x) w - addBInner S x ∧
          3 / 4 * (addBEnd S x - w) ≤
            addBOuter S x - action (addBInner S x) (addBDelta S x) w := by
  let D := additiveBRoomData S
  let q := addBInner S x
  let Q := addBOuter S x
  let δ := addBDelta S x
  let p := addBEnd S x
  have hM : 0 ≤ addBPowerMass D := addBPowerMass_nonneg D
  have hexp : 1 ≤ Real.exp (addBPowerMass D) := Real.one_le_exp hM
  have hfactor : 1 ≤ Real.exp (addBPowerMass D) * (1 + |D.boundRatio|) := by
    have hratio : 1 ≤ 1 + |D.boundRatio| := by
      linarith [abs_nonneg D.boundRatio]
    calc
      1 = 1 * 1 := by ring
      _ ≤ Real.exp (addBPowerMass D) * (1 + |D.boundRatio|) :=
        mul_le_mul hexp hratio (by positivity) (by positivity)
  have hbudget : addBBudget D ≤ 1 / 64 := by
    unfold addBBudget
    rw [div_le_iff₀ (by positivity)]
    have hden : 64 ≤ 64 * Real.exp (addBPowerMass D) * (1 + |D.boundRatio|) := by
      nlinarith [hfactor]
    nlinarith [hden]
  have hmin : min (min (1 : ℝ) S.profileRadius) S.stateRadius ≤ 1 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hamp64 : M.amp ≤ 1 / 64 := by
    calc
      M.amp ≤ addBBudget D * min (min 1 S.profileRadius) S.stateRadius := M.amp_le
      _ ≤ addBBudget D :=
        calc
          addBBudget D * min (min 1 S.profileRadius) S.stateRadius ≤
              addBBudget D * 1 :=
            mul_le_mul_of_nonneg_left hmin (addBBudget_pos D).le
          _ = addBBudget D := by ring
      _ ≤ 1 / 64 := hbudget
  have hx' : x ∈ admitBox S.slow.count S.left.count S.right.count S.ordinaryDimension
      M.thr M.amp M.inRad M.pSlack S.stateCenter S.parameterCenter := by
    simpa [AddBRoom.domain] using hx
  rcases hx' with ⟨hthr, hbox⟩
  rcases hbox with ⟨hQbox, hbox⟩
  rcases hbox with ⟨hδbox, _⟩
  have hthrq : addBThr D < q := by
    exact lt_trans (lt_of_le_of_lt (le_max_right 1 (addBThr D)) M.thr_large) hthr
  have h1q : 1 < q := by
    exact lt_trans (lt_of_le_of_lt (le_max_left 1 (addBThr D)) M.thr_large) hthr
  have hqmass : 2 * (1 + addBPowerMass D) < q := by
    simpa [addBThr] using hthrq
  have hδsmall : |δ| < 1 / 32 := by
    dsimp [δ, addBDelta, D]
    exact lt_of_lt_of_le hδbox (le_trans hamp64 (by norm_num))
  have hδquarter : |δ| ≤ 1 / 4 := by norm_num at hδsmall ⊢; linarith
  have hspec := certOuterEndpoint_spec S.slow.count S.left.count S.right.count
    S.ordinaryDimension x h1q hQbox (by linarith [hδsmall])
  have hqp : q < p := by simpa [q, p, addBInner, addBEnd] using hspec.1
  have hAeq : action q δ p = Q := by
    simpa [q, δ, p, Q, addBInner, addBDelta, addBEnd, addBOuter] using hspec.2
  have hqpos : 0 < q := by linarith
  have hppos : 0 < p := lt_trans hqpos hqp
  have hQpert : |Q - p| ≤ |δ| * (p - q) := by
    have hb := action_perturbation_bound (δ := δ) hqpos hqp.le
    rw [hAeq] at hb
    exact hb
  have hQpert' : |Q - p| ≤ (1 / 4) * (p - q) :=
    le_trans hQpert (mul_le_mul_of_nonneg_right hδquarter (sub_nonneg.mpr hqp.le))
  have hQlo : 3 * p ≤ 4 * Q := by
    have habs := abs_le.mp hQpert'
    linarith [habs.1]
  have hQhi : 4 * Q ≤ 5 * p := by
    have habs := abs_le.mp hQpert'
    linarith [habs.2]
  refine ⟨?_, ?_, hδsmall, hqp, hAeq, hQlo, hQhi, ?_⟩
  · simpa [q, D] using hqmass
  · simpa [q] using h1q
  intro w hw
  rcases hw with ⟨hqw, hwp⟩
  have hwpos : 0 < w := lt_of_lt_of_le hqpos hqw
  have hleftpert : |action q δ w - w| ≤ |δ| * (w - q) :=
    action_perturbation_bound hqpos hqw
  have hleftpert' : |action q δ w - w| ≤ (1 / 4) * (w - q) :=
    le_trans hleftpert (mul_le_mul_of_nonneg_right hδquarter (sub_nonneg.mpr hqw))
  have hleftform : action q δ w - q = (w - q) + (action q δ w - w) := by ring
  have hleft : 3 / 4 * (w - q) ≤ action q δ w - q := by
    have habs := abs_le.mp hleftpert'
    rw [hleftform]
    linarith [habs.1]
  have hqw' : q ≤ w := by simpa [q] using hqw
  have hqdiv : q / w ≤ 1 := (div_le_iff₀ hwpos).2 (by simpa using hqw')
  have hqdiv0 : 0 ≤ q / w := div_nonneg hqpos.le hwpos.le
  have hδ' : |δ * (q / w)| ≤ 1 / 4 := by
    calc
      |δ * (q / w)| = |δ| * (q / w) := by rw [abs_mul, abs_of_nonneg hqdiv0]
      _ ≤ |δ| * 1 := mul_le_mul_of_nonneg_left hqdiv (abs_nonneg δ)
      _ ≤ 1 / 4 := by simpa using hδquarter
  have hrightpert : |action w (δ * (q / w)) p - p| ≤
      |δ * (q / w)| * (p - w) :=
    action_perturbation_bound hwpos hwp
  have hrightpert' : |action w (δ * (q / w)) p - p| ≤ (1 / 4) * (p - w) :=
    le_trans hrightpert (mul_le_mul_of_nonneg_right hδ' (sub_nonneg.mpr hwp))
  have hlogid : Real.log (p / q) - Real.log (w / q) = Real.log (p / w) := by
    rw [Real.log_div hppos.ne' hqpos.ne', Real.log_div hwpos.ne' hqpos.ne',
      Real.log_div hppos.ne' hwpos.ne']
    ring
  have hside : action w (δ * (q / w)) p - w = Q - action q δ w := by
    calc
      action w (δ * (q / w)) p - w = (p - w) + δ * q * Real.log (p / w) := by
        simp [action]
        field_simp [hwpos.ne']
        ring
      _ = action q δ p - action q δ w := by
        simp only [action]
        rw [← hlogid]
        ring
      _ = Q - action q δ w := by rw [hAeq]
  have hrightform : action w (δ * (q / w)) p - w =
      (p - w) + (action w (δ * (q / w)) p - p) := by ring
  have hright : 3 / 4 * (p - w) ≤ Q - action q δ w := by
    have habs := abs_le.mp hrightpert'
    rw [← hside, hrightform]
    linarith [habs.1]
  refine ⟨?_, ?_⟩
  · simpa [q] using hleft
  · simpa [p, Q, q, δ] using hright

end Hilbert16.PowerAnnuli
