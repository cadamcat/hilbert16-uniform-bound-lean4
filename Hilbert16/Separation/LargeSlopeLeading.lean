import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.LargeSlopeBackshift
import Hilbert16.Separation.OuterLeadingRatios
import Hilbert16.Separation.SourceWindows
/-!
The leading scale times the angular factor dominates the target gap. If the
outer logarithm, lowered by `log (1/q)`, stays within a bounded drop of the
target, then at the lowered position the target gap persists, the cutoff node
dominates it, and the cutoff node is a multiple of the leading scale there;
the backshift brings this back as `e^{f_σ} q`.
Source: §3, lines 701–760.
-/

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {p : Fin m}

/-- A positive relative quantity `d ≤ q ≤ 1` gives `log (1/q) · d ≤ 1`. -/
theorem neg_log_mul_le_one {q d : ℝ} (hd : 0 < d) (hdq : d ≤ q) :
    -Real.log q * d ≤ 1 := by
  have hq : 0 < q := hd.trans_le hdq
  have hlog : Real.log d ≤ Real.log q := Real.log_le_log hd hdq
  have hinv := Real.one_sub_inv_le_log_of_pos hd
  have h1 : -Real.log q ≤ d⁻¹ - 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hd.le
  have h3 : (d⁻¹ - 1) * d = 1 - d := by field_simp
  linarith

/-- The backshift bound: the leading scale times the angular factor `q`
dominates a fixed fraction of the target gap. -/
theorem leading_scale_mul_ge_gap (i : ι) (horder : 2 ≤ (A.test i).geometry.jetOrder)
    (hp : 0 < p.val) {r σ : Fin m} (hpσ : p < σ) (hr : r ∉ Set.range F.freeNode)
    (hrq : r ≤ previousLevel p hp) (hbefore : ∀ l, l < σ → F.coefficient r l = 0)
    {C0 ua u D2 q : ℝ} (hC : (A.test i).geometry.constant ≤ C0) (hC0 : A.commonBound ≤ C0)
    (hua : (A.test i).geometry.commonStart < ua)
    (hposa : ∀ (j : Fin m) (hj : j.val + 1 < m),
      0 < (A.test i).path.referenceLog j ua - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ ua)
    (hu : (A.test i).geometry.commonStart + 1 ≤ u)
    (hJ1 : 1 ≤ (A.test i).path.referenceLog p u - (A.test i).path.referenceLog σ u)
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hdq : ((A.test i).path.rate p u - (A.test i).path.rate σ u) / (A.test i).path.rate p u ≤ q)
    (hD2 : 0 ≤ D2)
    (hdrop : (A.test i).path.referenceLog p ua - D2 ≤ (A.test i).path.referenceLog p u + Real.log q)
    (hfD2 : (A.test i).geometry.constant * D2 + 1 ≤ (A.test i).path.referenceLog p u + Real.log q)
    (hshort : 2 * (-Real.log q) / (A.test i).path.rate p u < 1)
    (hsmallp : (A.test i).geometry.constant ^ 2 *
      (1 + Real.log ((A.test i).path.referenceLog p u)) ^ (A.test i).geometry.polylogPower *
        (2 * (-Real.log q) / (A.test i).path.rate p u) ≤ 1 / 2)
    (hsmallJ : (A.test i).geometry.constant ^ 2 *
      (1 + Real.log ((A.test i).path.referenceLog p u - (A.test i).path.referenceLog σ u)) ^
        (A.test i).geometry.polylogPower * (2 * (-Real.log q) / (A.test i).path.rate p u) ≤ 1 / 2) :
    precedingGap (A.test i).path p hp ua * Real.exp (-(C0 * D2)) - C0 ≤
      Real.exp 5 * (∑ l, |F.coefficient r l|) *
        (Real.exp ((A.test i).path.referenceLog σ u) * q) := by
  set P := (A.test i).path with hP
  set geometry := (A.test i).geometry with hgeometry
  have hgC := geometry.constant_positive
  have hcu : geometry.commonStart < u := by linarith
  set L := -Real.log q with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; linarith [Real.log_nonpos hq0.le hq1]
  have hΛ := rate_pos_of_commonStart_lt geometry p hcu
  have hwin : geometry.commonStart < u - 2 * L / P.rate p u := by linarith
  obtain ⟨u', hu'1, hu'2, hval, hJ⟩ := exists_backshift_point geometry horder hpσ hL0 hcu hwin hJ1
    hsmallp hsmallJ
  have hcu' : geometry.commonStart < u' := hwin.trans_le hu'1
  -- the target gap persists at the lowered position
  have hval' : P.referenceLog p u' = P.referenceLog p u + Real.log q := by rw [hval, hLdef]; ring
  obtain ⟨_, hposz', hgz'⟩ := source_window geometry hp hD2 hua hcu' hposa
    (by rw [hval']; linarith) (by rw [hval']; exact hfD2)
  have horder' := antitone_referenceLog_of_adjacent P u' (fun j hj => by linarith [hposz' j hj])
  -- the gap to the leading child grows by at most five
  have hσpu : P.referenceLog σ u' ≤ P.referenceLog p u' := horder' hpσ.le
  have hJdiff := hJ (by linarith)
  have hd : 0 < (P.rate p u - P.rate σ u) / P.rate p u := by
    have := geometry.real_rate_order true p p σ u (by rw [geometry.common_start]; exact hcu) hpσ
    exact div_pos (by linarith) hΛ
  have hLd := neg_log_mul_le_one hd hdq
  rw [← hLdef] at hLd
  have hJ5 : (P.referenceLog p u - P.referenceLog σ u) - (P.referenceLog p u' - P.referenceLog σ u') ≤
      5 := by linarith
  have hσshift : P.referenceLog σ u' - 5 ≤ P.referenceLog σ u + Real.log q := by
    linarith [hJ5, hval']
  have hexpq : Real.exp (P.referenceLog σ u') ≤
      Real.exp 5 * (Real.exp (P.referenceLog σ u) * q) := by
    have h := Real.exp_le_exp.mpr hσshift
    rw [Real.exp_add, Real.exp_log hq0, Real.exp_sub] at h
    rw [div_le_iff₀ (Real.exp_pos _)] at h
    linarith
  -- the cutoff node dominates the target gap and is a multiple of the leading scale
  have hdep := referenceLog_dependent_le_outer_scale (A := A) (p := σ) i hcu' hr hbefore
    (fun l hl => horder' hl)
  have hrq' : P.referenceLog (previousLevel p hp) u' ≤ P.referenceLog r u' := horder' hrq
  have hfp0 : 0 ≤ P.referenceLog p u' := by
    rw [hval']; linarith [mul_nonneg hgC.le hD2]
  have hgap_u' : precedingGap P p hp u' ≤ P.referenceLog r u' := by
    unfold precedingGap; linarith
  have hga0 : 0 ≤ precedingGap P p hp ua := by
    have hlt : previousLevel p hp < p := by change p.val - 1 < p.val; omega
    have := antitone_referenceLog_of_adjacent P ua (fun j hj => by linarith [hposa j hj]) hlt.le
    unfold precedingGap; linarith
  have hexpC : Real.exp (-(C0 * D2)) ≤ Real.exp (-(geometry.constant * D2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hgz : precedingGap P p hp ua * Real.exp (-(C0 * D2)) ≤ precedingGap P p hp u' := by
    have := mul_le_mul_of_nonneg_left hexpC hga0
    have hgz'' : precedingGap P p hp ua * Real.exp (-(geometry.constant * D2)) ≤
        precedingGap P p hp u' := hgz'
    linarith
  have hS : 0 ≤ ∑ l, |F.coefficient r l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hscale : (∑ l, |F.coefficient r l|) * P.scale σ u' ≤
      (∑ l, |F.coefficient r l|) * (Real.exp 5 * (Real.exp (P.referenceLog σ u) * q)) :=
    mul_le_mul_of_nonneg_left hexpq hS
  have : (∑ l, |F.coefficient r l|) * (Real.exp 5 * (Real.exp (P.referenceLog σ u) * q)) =
      Real.exp 5 * (∑ l, |F.coefficient r l|) * (Real.exp (P.referenceLog σ u) * q) := by ring
  linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.leading_scale_mul_ge_gap
