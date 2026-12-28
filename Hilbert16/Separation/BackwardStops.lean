import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.ForwardStops
import Hilbert16.Separation.LeftHeights
import Hilbert16.Separation.RateTransport
/-!
Backward reference windows retain a large preceding slope. Ordered path
rates compare the reference increments, and logarithmic rate transport
bounds the ratio across a fixed reference drop. The earlier geometry ray
and its error bound remain explicit. Source: §3, lines 959–981.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- An ordered reference gap increases on the original closed real ray. -/
theorem strictMonoOn_referenceLog_gap (geometry : AngularGeometry P)
    {j l : Fin m} (hjl : j < l) :
    StrictMonoOn (fun u => P.referenceLog j u - P.referenceLog l u)
      (Ici geometry.commonStart) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact ((P.referenceLog_smooth j).continuous.sub
      (P.referenceLog_smooth l).continuous).continuousOn
  · intro u hu
    have hstart : geometry.commonStart < u := by
      simpa only [interior_Ici, mem_Ioi] using hu
    have hd := ((P.referenceLog_smooth j).differentiable (by simp) u).hasDerivAt.sub
      ((P.referenceLog_smooth l).differentiable (by simp) u).hasDerivAt
    change 0 < deriv (P.referenceLog j - P.referenceLog l) u
    rw [hd.deriv]
    exact sub_pos.mpr (geometry.real_rate_order true j j l u
      (by rwa [geometry.common_start]) hjl)

/-- The increase of a later reference logarithm is no larger than that of
an earlier one on any forward subinterval of the original geometry ray. -/
theorem referenceLog_increment_le_of_le (geometry : AngularGeometry P)
    {j l : Fin m} (hjl : j ≤ l) {u v : ℝ}
    (hu : geometry.commonStart ≤ u) (huv : u ≤ v) :
    P.referenceLog l v - P.referenceLog l u ≤
      P.referenceLog j v - P.referenceLog j u := by
  rcases eq_or_lt_of_le hjl with h | h
  · rw [h]
  · have hgap := (strictMonoOn_referenceLog_gap geometry h).monotoneOn
      hu (hu.trans huv) huv
    linarith only [hgap]

/-- Across a bounded reference increase, the ratio of two ordered positive
path rates changes by at most the product of their transport factors. -/
theorem path_rate_ratio_le_mul_exp_reference_drop (geometry : AngularGeometry P)
    {j l : Fin m} (hjl : j ≤ l) {u v η L : ℝ}
    (hu : geometry.commonStart < u) (huv : u ≤ v) (hη : 0 ≤ η)
    (herror : ∀ w ∈ Icc u v, geometry.error.value w ≤ η)
    (hdrop : P.referenceLog j v - P.referenceLog j u ≤ L) :
    P.rate j v / P.rate l v ≤
      (P.rate j u / P.rate l u) * Real.exp (2 * η * L) := by
  have hv : geometry.commonStart < v := hu.trans_le huv
  have hjpos := geometry.rates_positive true j u (by rwa [geometry.common_start])
  have hlupos := geometry.rates_positive true l u (by rwa [geometry.common_start])
  have hlvpos := geometry.rates_positive true l v (by rwa [geometry.common_start])
  have hjinc := (strictMonoOn_referenceLog geometry j).monotoneOn hu.le hv.le huv
  have hlinc := (strictMonoOn_referenceLog geometry l).monotoneOn hu.le hv.le huv
  have hldrop := (referenceLog_increment_le_of_le geometry hjl hu.le huv).trans hdrop
  have hforward := path_rate_le_mul_exp_abs_referenceLog_sub geometry j hu hv
    (by simpa only [uIcc_of_le huv] using herror)
  rw [abs_of_nonneg (sub_nonneg.mpr hjinc)] at hforward
  have hjbound : P.rate j v ≤ P.rate j u * Real.exp (η * L) :=
    hforward.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdrop hη)) hjpos.le)
  have hbackward := path_rate_le_mul_exp_abs_referenceLog_sub geometry l hv hu
    (by simpa only [uIcc_of_ge huv] using herror)
  rw [abs_sub_comm (P.referenceLog l u), abs_of_nonneg (sub_nonneg.mpr hlinc)] at hbackward
  have hlbound : P.rate l u ≤ P.rate l v * Real.exp (η * L) :=
    hbackward.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hldrop hη)) hlvpos.le)
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ hlvpos hlupos).mpr
  calc
    _ ≤ (P.rate j u * Real.exp (η * L)) * (P.rate l v * Real.exp (η * L)) :=
      mul_le_mul hjbound hlbound hlupos.le (by positivity)
    _ = (P.rate j u * Real.exp (2 * η * L)) * P.rate l v := by
      rw [show 2 * η * L = η * L + η * L by ring, Real.exp_add]
      ring

/-- The relative preceding slope plus one is exactly the ordered rate
ratio whenever the current rate is nonzero. -/
theorem one_add_precedingSlope_eq_rate_ratio (p : Fin m) (hp : 0 < p.val)
    {u : ℝ} (hcurrent : P.rate p u ≠ 0) :
    1 + precedingSlope P p hp u = P.rate (previousLevel p hp) u / P.rate p u := by
  dsimp only [precedingSlope, precedingGapSpeed]
  rw [sub_div, div_self hcurrent]
  ring

/-- A bounded preceding-reference drop retains any desired slope floor
when the target ratio has paid the fixed transport factor. -/
theorem precedingSlope_ge_of_reference_drop (geometry : AngularGeometry P)
    (p : Fin m) (hp : 0 < p.val) {u v μ η L : ℝ}
    (hu : geometry.commonStart < u) (huv : u ≤ v) (hη : 0 ≤ η)
    (herror : ∀ w ∈ Icc u v, geometry.error.value w ≤ η)
    (hdrop : P.referenceLog (previousLevel p hp) v -
      P.referenceLog (previousLevel p hp) u ≤ L)
    (hlarge : (1 + μ) * Real.exp (2 * η * L) ≤ 1 + precedingSlope P p hp v) :
    μ ≤ precedingSlope P p hp u := by
  have hprevious : previousLevel p hp ≤ p := by
    change p.val - 1 ≤ p.val
    omega
  have hcurrentu := geometry.rates_positive true p u (by rwa [geometry.common_start])
  have hcurrentv := geometry.rates_positive true p v (by
    rw [geometry.common_start]
    exact hu.trans_le huv)
  have hratio := path_rate_ratio_le_mul_exp_reference_drop geometry hprevious hu huv hη
    herror hdrop
  rw [← one_add_precedingSlope_eq_rate_ratio p hp hcurrentu.ne',
    ← one_add_precedingSlope_eq_rate_ratio p hp hcurrentv.ne'] at hratio
  have hboth := hlarge.trans hratio
  nlinarith only [hboth, Real.exp_pos (2 * η * L)]

/-- A supplied earlier point with reference slack gives an exact backward
reference cut, together with both bounds on its entire closed window. -/
theorem exists_backward_referenceLog_drop (geometry : AngularGeometry P) (j : Fin m)
    {t a L : ℝ} (ht : geometry.commonStart < t) (hta : t < a) (hL : 0 < L)
    (hslack : P.referenceLog j t ≤ P.referenceLog j a - L) :
    ∃ left ∈ Ico t a, P.referenceLog j left = P.referenceLog j a - L ∧
      ∀ u ∈ Icc left a, 0 ≤ P.referenceLog j a - P.referenceLog j u ∧
        P.referenceLog j a - P.referenceLog j u ≤ L := by
  obtain ⟨left, hleft, hvalue⟩ := intermediate_value_Icc hta.le
    (P.referenceLog_smooth j).continuous.continuousOn
    ⟨hslack, by linarith only [hL]⟩
  have hlefta : left < a := lt_of_le_of_ne hleft.2 (by
    intro h
    rw [h] at hvalue
    linarith only [hvalue, hL])
  refine ⟨left, ⟨hleft.1, hlefta⟩, hvalue, ?_⟩
  intro u hu
  have hleftStart : geometry.commonStart ≤ left := ht.le.trans hleft.1
  have huStart : geometry.commonStart ≤ u := hleftStart.trans hu.1
  have haStart : geometry.commonStart ≤ a := huStart.trans hu.2
  have hlower := (strictMonoOn_referenceLog geometry j).monotoneOn hleftStart huStart hu.1
  have hupper := (strictMonoOn_referenceLog geometry j).monotoneOn huStart haStart hu.2
  constructor <;> linarith only [hlower, hupper, hvalue]

/-- An exact backward preceding-reference window has a uniform slope floor
from explicit earlier-ray, reference-slack and geometry-error guards. -/
theorem exists_backward_preceding_window (geometry : AngularGeometry P)
    (p : Fin m) (hp : 0 < p.val) {t a μ η L : ℝ}
    (ht : geometry.commonStart < t) (hta : t < a) (hη : 0 ≤ η) (hL : 0 < L)
    (herror : ∀ u ∈ Icc t a, geometry.error.value u ≤ η)
    (hslack : P.referenceLog (previousLevel p hp) t ≤
      P.referenceLog (previousLevel p hp) a - L)
    (hlarge : (1 + μ) * Real.exp (2 * η * L) ≤ 1 + precedingSlope P p hp a) :
    ∃ left ∈ Ico t a,
      P.referenceLog (previousLevel p hp) left = P.referenceLog (previousLevel p hp) a - L ∧
      ∀ u ∈ Icc left a, μ ≤ precedingSlope P p hp u ∧
        0 ≤ P.referenceLog (previousLevel p hp) a - P.referenceLog (previousLevel p hp) u ∧
        P.referenceLog (previousLevel p hp) a - P.referenceLog (previousLevel p hp) u ≤ L := by
  obtain ⟨left, hleft, hvalue, hdrop⟩ := exists_backward_referenceLog_drop geometry
    (previousLevel p hp) ht hta hL hslack
  refine ⟨left, hleft, hvalue, ?_⟩
  intro u hu
  have htu : t ≤ u := hleft.1.trans hu.1
  refine ⟨precedingSlope_ge_of_reference_drop geometry p hp (ht.trans_le htu) hu.2 hη
    (fun w hw => herror w ⟨htu.trans hw.1, hw.2⟩) (hdrop u hu).2 hlarge, hdrop u hu⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.strictMonoOn_referenceLog_gap
#print axioms Hilbert16.Separation.referenceLog_increment_le_of_le
#print axioms Hilbert16.Separation.path_rate_ratio_le_mul_exp_reference_drop
#print axioms Hilbert16.Separation.one_add_precedingSlope_eq_rate_ratio
#print axioms Hilbert16.Separation.precedingSlope_ge_of_reference_drop
#print axioms Hilbert16.Separation.exists_backward_referenceLog_drop
#print axioms Hilbert16.Separation.exists_backward_preceding_window
