import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar11
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
/-!
# EarlierTerms

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem exp_le_one_div_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    let φ : ℝ → ℝ := fun t => Real.exp t * (1 - t)
    have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt φ (-(t * Real.exp t)) t := by
      intro t _
      have hexp : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        (hasDerivAt_id t).const_sub 1
      have hmul := hexp.mul hlin
      exact hmul.congr_deriv (by ring)
    have hcont : ContinuousOn φ (Icc 0 x) :=
      (Real.continuous_exp.mul (continuous_const.sub continuous_id)).continuousOn
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope φ (fun t => -(t * Real.exp t)) hxpos hcont hderiv
    have hslope' : -(c * Real.exp c) * (x - 0) = φ x - φ 0 := by
      have hxne : x - 0 ≠ 0 := sub_ne_zero.mpr hxpos.ne'
      rw [eq_div_iff hxne] at hslope
      exact hslope
    have hnonpos : -(c * Real.exp c) * (x - 0) ≤ 0 := by
      have hc0 : 0 ≤ c := hc.1.le
      have hce : 0 ≤ c * Real.exp c := mul_nonneg hc0 (Real.exp_pos _).le
      have hx0' : 0 ≤ x - 0 := by simpa using hx0
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hce) hx0'
    have hφ : φ x ≤ φ 0 := by linarith [hslope', hnonpos]
    have h0 : φ 0 = 1 := by simp [φ]
    have hprod : Real.exp x * (1 - x) ≤ 1 := by simpa [φ, h0] using hφ
    have hden : 0 < 1 - x := by linarith
    exact (le_div_iff₀ hden).mpr hprod

theorem exp_one_eighth_le : Real.exp (1 / 8) ≤ 8 / 7 := by
  have h := exp_le_one_div_one_sub (x := (1 : ℝ) / 8) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem collar_factor_le_three_halves {err : ℝ} (herr0 : 0 ≤ err) (herr : err ≤ 1 / 8) :
    Real.exp err * (5 / 4 + err / 4) ≤ 3 / 2 := by
  have hexp : Real.exp err ≤ 8 / 7 := (Real.exp_le_exp.mpr herr).trans exp_one_eighth_le
  have hlin : 5 / 4 + err / 4 ≤ 41 / 32 := by linarith
  have hnn : 0 ≤ 5 / 4 + err / 4 := by linarith
  have hmul : Real.exp err * (5 / 4 + err / 4) ≤ (8 / 7) * (41 / 32) :=
    mul_le_mul hexp hlin hnn (by positivity)
  have hnum : (8 / 7) * (41 / 32) ≤ (3 : ℝ) / 2 := by norm_num
  exact hmul.trans hnum

theorem earlier_signedPhase_abs_diff {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u v good : ℝ}
    (hu : (G.room sign j).start < u)
    (hv : v ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u))
    (hgood : good ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u)) :
    |signedPhase G sign j j u v - signedPhase G sign j j u good| ≤
      (1 + G.error.value u) * P.rate j u * |v - good| := by
  by_cases hvg : v = good
  · simp [hvg]
  · let φ := signedPhase G sign j j u
    let φ' : ℝ → ℝ := fun t =>
      fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign u t) Complex.I
    let a := min v good
    let b := max v good
    have hab : a < b := by
      rcases lt_trichotomy v good with h | h | h
      · simpa [a, b, min_eq_left h.le, max_eq_right h.le] using h
      · exact absurd h hvg
      · simpa [a, b, min_eq_right h.le, max_eq_left h.le] using h
    have hlower : (G.room sign j).lower u < a := by
      rw [lt_min_iff]
      exact ⟨hv.1, hgood.1⟩
    have hupper : b < (G.room sign j).upper u := by
      rw [max_lt_iff]
      exact ⟨hv.2, hgood.2⟩
    have hseg (t : ℝ) (ht : t ∈ Icc a b) :
        t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u) :=
      ⟨lt_of_lt_of_le hlower ht.1, lt_of_le_of_lt ht.2 hupper⟩
    have hdom (t : ℝ) (ht : t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u)) :
        atHeight sign u t ∈ (G.room sign j).domain :=
      (atHeight_mem_band_iff _ _ _).mpr ⟨hu, ht.1, ht.2⟩
    have hcont : ContinuousOn φ (Icc a b) := by
      intro t ht
      simpa [φ] using
        (hasDerivAt_signedPhase G (l := j) (hdom t (hseg t ht))).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t := by
      intro t ht
      simpa [φ, φ'] using
        hasDerivAt_signedPhase G (l := j) (hdom t (hseg t ⟨ht.1.le, ht.2.le⟩))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hab hcont hderiv
    have hc_dom : atHeight sign u c ∈ (G.room sign j).domain :=
      hdom c (hseg c ⟨hc.1.le, hc.2.le⟩)
    have hspeed := G.angular_speed sign j j (atHeight sign u c) le_rfl hc_dom
    rw [atHeight_re] at hspeed
    have hφ' : |φ' c| ≤ (1 + G.error.value u) * P.rate j u := by
      have habs : |φ' c - P.rate j u| ≤ G.error.value u * P.rate j u := by
        simpa [φ'] using hspeed
      have hrate_nonneg : 0 ≤ P.rate j u := (G.rates_positive sign j u hu).le
      calc |φ' c| = |(φ' c - P.rate j u) + P.rate j u| := by rw [sub_add_cancel]
        _ ≤ |φ' c - P.rate j u| + |P.rate j u| := abs_add_le _ _
        _ ≤ G.error.value u * P.rate j u + P.rate j u :=
            add_le_add habs (le_of_eq (abs_of_nonneg hrate_nonneg))
        _ = (1 + G.error.value u) * P.rate j u := by ring
    have hmul : φ' c * (b - a) = φ b - φ a := by
      rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
      exact hslope
    have hdiff : |φ b - φ a| ≤ (1 + G.error.value u) * P.rate j u * (b - a) := by
      rw [← hmul, abs_mul, abs_of_pos (sub_pos.mpr hab)]
      exact mul_le_mul_of_nonneg_right hφ' (sub_nonneg.mpr hab.le)
    have hspan : |v - good| = b - a := by
      rcases le_total v good with h | h
      · rw [show a = v from min_eq_left h, show b = good from max_eq_right h,
          abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [show a = good from min_eq_right h, show b = v from max_eq_left h,
          abs_of_nonneg (sub_nonneg.mpr h)]
    have hphase : |φ v - φ good| = |φ b - φ a| := by
      rcases le_total v good with h | h
      · rw [show a = v from min_eq_left h, show b = good from max_eq_right h, abs_sub_comm]
      · rw [show a = good from min_eq_right h, show b = v from max_eq_left h]
    calc |φ v - φ good| = |φ b - φ a| := hphase
      _ ≤ (1 + G.error.value u) * P.rate j u * (b - a) := hdiff
      _ = (1 + G.error.value u) * P.rate j u * |v - good| := by rw [hspan]

theorem collar_scale_re_upper {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar) :
    ((G.determination sign j).scale j z).re ≤
      Real.exp (G.error.value z.re) * (5 / 4 + G.error.value z.re / 4) *
        G.epsilon j * P.joinCost j z.re := by
  let room := G.room sign j
  have hstart : room.start < z.re := hz.1.1
  let u := z.re
  let v := signedHeight sign z
  let good := room.good u
  have hord := room.ordered u hstart
  have hcolw : 0 < room.collarWidth u := room.collar_positive u hstart
  have hsidew : 0 < room.sideWidth u := room.side_positive u hstart
  have hvabs := abs_lt.mp hz.2
  have hgoodWidth : good - room.collarWidth u < v ∧ v < good + room.collarWidth u := by
    constructor <;> linarith [hvabs.1, hvabs.2]
  have hv_mem : v ∈ Ioo (room.lower u) (room.upper u) := by
    refine ⟨?_, ?_⟩
    · linarith [hord.1, hgoodWidth.1]
    · linarith [hord.2.1, hord.2.2, hsidew, hgoodWidth.2]
  have hgood_mem : good ∈ Ioo (room.lower u) (room.upper u) := by
    refine ⟨?_, ?_⟩
    · linarith [hord.1, hcolw]
    · linarith [hord.2.1, hord.2.2, hsidew, hcolw]
  have hrate : 0 < P.rate j u := G.rates_positive sign j u hstart
  have herr : 0 ≤ G.error.value u := G.error.nonnegative u
  have hosc := earlier_signedPhase_abs_diff G sign j hstart hv_mem hgood_mem
  have hK : 0 < (1 + G.error.value u) * P.rate j u := by nlinarith
  have hwidth : room.collarWidth u ≤ G.epsilon j / (4 * (P.rate j u) ^ 2) :=
    G.collar_width_quarter sign j u hstart
  have hphase : |signedPhase G sign j j u v - signedPhase G sign j j u good| <
      (1 + G.error.value u) * G.epsilon j / (4 * P.rate j u) := by
    have hstep : (1 + G.error.value u) * P.rate j u * |v - good| <
        (1 + G.error.value u) * P.rate j u * room.collarWidth u :=
      mul_lt_mul_of_pos_left hz.2 hK
    have hquart : (1 + G.error.value u) * P.rate j u * room.collarWidth u ≤
        (1 + G.error.value u) * G.epsilon j / (4 * P.rate j u) := by
      have hnn : 0 ≤ (1 + G.error.value u) * P.rate j u := hK.le
      have hmul := mul_le_mul_of_nonneg_left hwidth hnn
      have hrate0 : P.rate j u ≠ 0 := hrate.ne'
      calc (1 + G.error.value u) * P.rate j u * room.collarWidth u
          ≤ (1 + G.error.value u) * P.rate j u * (G.epsilon j / (4 * (P.rate j u) ^ 2)) := hmul
        _ = (1 + G.error.value u) * G.epsilon j / (4 * P.rate j u) := by
            field_simp [hrate0]
    exact hosc.trans_lt (hstep.trans_le hquart)
  have hcos_phase (t : ℝ) : Real.cos (signedPhase G sign j j u t) =
      Real.cos (((G.determination sign j).logarithm j (atHeight sign u t)).im) := by
    cases sign <;> simp [signedPhase, lateralSign, Real.cos_neg]
  have hcos_good : Real.cos (signedPhase G sign j j u good) = G.epsilon j / P.rate j u := by
    rw [hcos_phase good]
    exact G.good_equation sign j u hstart
  have hlip := Real.abs_cos_sub_cos_le
    (signedPhase G sign j j u v) (signedPhase G sign j j u good)
  have hcos_v : Real.cos (signedPhase G sign j j u v) <
      (5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u) := by
    have hdrop : Real.cos (signedPhase G sign j j u v) ≤
        Real.cos (signedPhase G sign j j u good) +
          |signedPhase G sign j j u v - signedPhase G sign j j u good| := by
      linarith [(abs_le.mp hlip).2]
    have hsum : G.epsilon j / P.rate j u +
        (1 + G.error.value u) * G.epsilon j / (4 * P.rate j u) =
        (5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u) := by
      field_simp [hrate.ne']
      ring
    have hstrict : Real.cos (signedPhase G sign j j u good) +
        |signedPhase G sign j j u v - signedPhase G sign j j u good| <
        (5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u) := by
      rw [hcos_good, ← hsum]
      linarith [hphase]
    exact hdrop.trans_lt hstrict
  have hz_at : z = atHeight sign u v := (atHeight_signedHeight sign z).symm
  have hcos_im : Real.cos (((G.determination sign j).logarithm j z).im) <
      (5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u) := by
    rw [hz_at, ← hcos_phase v]
    exact hcos_v
  have hreal := G.angular_real sign j j z le_rfl hz.1
  have hlog : ((G.determination sign j).logarithm j z).re ≤
      P.referenceLog j u + G.error.value u := by
    linarith [(abs_le.mp hreal).2]
  have hexp : Real.exp (((G.determination sign j).logarithm j z).re) ≤
      Real.exp (P.referenceLog j u) * Real.exp (G.error.value u) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hlog])
  have hB : 0 ≤ (5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u) := by
    apply mul_nonneg
    · linarith [herr]
    · exact div_nonneg (G.epsilon_positive j).le hrate.le
  rw [BandDetermination.scale, Complex.exp_re]
  have hprod : Real.exp (((G.determination sign j).logarithm j z).re) *
      Real.cos (((G.determination sign j).logarithm j z).im) ≤
      Real.exp (((G.determination sign j).logarithm j z).re) *
        ((5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u)) :=
    mul_le_mul_of_nonneg_left hcos_im.le (Real.exp_pos _).le
  calc Real.exp (((G.determination sign j).logarithm j z).re) *
        Real.cos (((G.determination sign j).logarithm j z).im)
      ≤ Real.exp (((G.determination sign j).logarithm j z).re) *
          ((5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u)) := hprod
    _ ≤ (Real.exp (P.referenceLog j u) * Real.exp (G.error.value u)) *
          ((5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u)) :=
        mul_le_mul_of_nonneg_right hexp hB
    _ = Real.exp (G.error.value u) * (5 / 4 + G.error.value u / 4) *
          G.epsilon j * P.joinCost j u := by
        rw [FreePath.joinCost, FreePath.scale]
        field_simp [hrate.ne']

theorem collar_scale_re_three_halves {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar) (herr : G.error.value z.re ≤ 1 / 8) :
    ((G.determination sign j).scale j z).re ≤
      (3 / 2) * G.epsilon j * P.joinCost j z.re := by
  have hupper := collar_scale_re_upper G sign j z hz
  have hstart : (G.room sign j).start < z.re := hz.1.1
  have hrate : 0 < P.rate j z.re := G.rates_positive sign j z.re hstart
  have hjoin : 0 ≤ P.joinCost j z.re := div_nonneg (Real.exp_pos _).le hrate.le
  have hε : 0 ≤ G.epsilon j := (G.epsilon_positive j).le
  have hfac := collar_factor_le_three_halves (G.error.nonnegative z.re) herr
  have hmul : Real.exp (G.error.value z.re) * (5 / 4 + G.error.value z.re / 4) *
      (G.epsilon j * P.joinCost j z.re) ≤
      (3 / 2) * (G.epsilon j * P.joinCost j z.re) :=
    mul_le_mul_of_nonneg_right hfac (mul_nonneg hε hjoin)
  calc ((G.determination sign j).scale j z).re
      ≤ Real.exp (G.error.value z.re) * (5 / 4 + G.error.value z.re / 4) *
          G.epsilon j * P.joinCost j z.re := hupper
    _ = Real.exp (G.error.value z.re) * (5 / 4 + G.error.value z.re / 4) *
          (G.epsilon j * P.joinCost j z.re) := by ring
    _ ≤ (3 / 2) * (G.epsilon j * P.joinCost j z.re) := hmul
    _ = (3 / 2) * G.epsilon j * P.joinCost j z.re := by ring

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
