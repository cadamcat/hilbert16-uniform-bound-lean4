import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.Pending.TerminalValueLocal
import Hilbert16.Separation.RateDefects
/-!
# A common exponential envelope for the terminal defects

The actual anti-Cauchy–Riemann defect of a terminal family's glued value is the finite
sum of its normalized supported sources. Their common prefactor, precision, source count
and doubly exponential cost growth give one amplitude `M` with defect at most `M e^{-x}`
on every domain of the family.
Source: 03-separation.tex:337–377,1128–1147 (eq:separation-uniform-source-envelope).
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

private lemma mul_exp_neg_le (u : ℝ) : u * Real.exp (-u) ≤ 1 / Real.exp 1 := by
  have h1 : u ≤ Real.exp (u - 1) := by
    have := Real.add_one_le_exp (u - 1)
    linarith
  have h2 : Real.exp (u - 1) = Real.exp u * (1 / Real.exp 1) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, one_div]
  rw [h2] at h1
  have h3 : u * Real.exp (-u) ≤ (Real.exp u * (1 / Real.exp 1)) * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-u)))
  have h4 : (Real.exp u * (1 / Real.exp 1)) * Real.exp (-u) = 1 / Real.exp 1 := by
    calc (Real.exp u * (1 / Real.exp 1)) * Real.exp (-u)
      _ = (Real.exp u * Real.exp (-u)) * (1 / Real.exp 1) := by ring
      _ = Real.exp (u + -u) * (1 / Real.exp 1) := by rw [← Real.exp_add]
      _ = Real.exp 0 * (1 / Real.exp 1) := by ring_nf
      _ = 1 * (1 / Real.exp 1) := by rw [Real.exp_zero]
      _ = 1 / Real.exp 1 := by ring
  exact h3.trans_eq h4

private lemma exp_neg_ge_helper (P c x : ℝ) (hP : 0 < P) (hc : 0 < c) :
    Real.exp (-P * Real.exp (c * Real.exp x)) ≤
      (1 / (P * c * Real.exp 1)) * Real.exp (-x) := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h1 : c * Real.exp x ≤ Real.exp (c * Real.exp x) := by
    have := Real.add_one_le_exp (c * Real.exp x)
    linarith
  have h2 : P * (c * Real.exp x) ≤ P * Real.exp (c * Real.exp x) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hP)
  have h3 : -P * Real.exp (c * Real.exp x) ≤ -(P * c * Real.exp x) := by
    linarith
  have h4 : Real.exp (-P * Real.exp (c * Real.exp x)) ≤ Real.exp (-(P * c * Real.exp x)) :=
    Real.exp_le_exp.mpr h3
  have hPc_pos : 0 < P * c := mul_pos hP hc
  have hu_le := mul_exp_neg_le (P * c * Real.exp x)
  have hnz : P * c * Real.exp x ≠ 0 := ne_of_gt (mul_pos hPc_pos hexp_pos)
  have h5 : Real.exp (-(P * c * Real.exp x)) =
      (1 / (P * c * Real.exp x)) * ((P * c * Real.exp x) * Real.exp (-(P * c * Real.exp x))) := by
    rw [← mul_assoc, one_div_mul_cancel hnz, one_mul]
  have h6 : Real.exp (-(P * c * Real.exp x)) ≤
      (1 / (P * c * Real.exp x)) * (1 / Real.exp 1) := by
    rw [h5]
    have hinv_pos : 0 ≤ 1 / (P * c * Real.exp x) :=
      le_of_lt (one_div_pos.mpr (mul_pos hPc_pos hexp_pos))
    exact mul_le_mul_of_nonneg_left hu_le hinv_pos
  have h7 : (1 / (P * c * Real.exp x)) * (1 / Real.exp 1) =
      (1 / (P * c * Real.exp 1)) * Real.exp (-x) := by
    rw [Real.exp_neg, ← one_div (Real.exp x)]
    calc (1 / (P * c * Real.exp x)) * (1 / Real.exp 1)
      _ = 1 / ((P * c * Real.exp x) * Real.exp 1) := by rw [one_div_mul_one_div]
      _ = 1 / ((P * c * Real.exp 1) * Real.exp x) := by ring_nf
      _ = (1 / (P * c * Real.exp 1)) * (1 / Real.exp x) := by rw [one_div_mul_one_div]
  exact h4.trans (h6.trans_eq h7)

private lemma norm_source_term_le
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) (sign : Bool)
    (j : Fin ((A.isolated q).next.coupled.packet () sign).sourceCount)
    (z : ℂ) (hz_side : z ∈ terminalInnerSide (A.isolated q) sign) (hz_left : A.left q < z.re) :
    ‖((A.isolated q).source sign j).value z‖ ≤
      A.bound * (1 / (A.precision * A.costExponent * Real.exp 1)) * Real.exp (-z.re) := by
  by_cases hnz : ((A.isolated q).source sign j).value z = 0
  · rw [hnz, norm_zero]
    have h1 : 0 ≤ A.bound := le_of_lt A.bound_positive
    have h2 : 0 < A.precision * A.costExponent * Real.exp 1 :=
      mul_pos (mul_pos A.precision_positive A.costExponent_positive) (Real.exp_pos 1)
    have h3 : 0 ≤ 1 / (A.precision * A.costExponent * Real.exp 1) := le_of_lt (one_div_pos.mpr h2)
    have h4 : 0 ≤ Real.exp (-z.re) := le_of_lt (Real.exp_pos (-z.re))
    exact mul_nonneg (mul_nonneg h1 h3) h4
  · have hpz : (((A.isolated q).next.coupled.packet () sign).source j).value z ≠ 0 := by
      intro hzero
      have hval : ((A.isolated q).source sign j).value z =
          (((A.isolated q).next.coupled.packet () sign).source j).value z * (A.isolated q).normalizer z :=
        (A.isolated q).source_value sign j z
      rw [hval, hzero, zero_mul] at hnz
      exact hnz rfl
    have hz_supp : z ∈ Function.support (((A.isolated q).next.coupled.packet () sign).source j).value :=
      Function.mem_support.mpr hpz
    have hz_domain : z ∈ ((A.isolated q).next.test.geometry.room sign
        (((A.isolated q).next.coupled.packet () sign).sourceBand j)).domain :=
      ((A.isolated q).next.coupled.packet () sign).source_in_band j hz_supp
    have hz_left_I : (A.isolated q).left ≤ z.re := by
      have : (A.isolated q).left < A.left q := A.left_after q
      exact le_of_lt (this.trans hz_left)
    have hz_ready : (A.isolated q).far.threshold.Ready (A.isolated q).next.test.path z.re :=
      (A.isolated q).ready_forward z.re hz_left_I
    have hest := ((A.isolated q).source sign j).estimate z hz_domain hz_ready
    have hpref : ((A.isolated q).source sign j).prefactor ≤ A.bound :=
      ((A.isolated q).source_prefactor sign j).trans (A.constant_bound q)
    have hprec : A.precision ≤ ((A.isolated q).source sign j).precision :=
      (A.precision_bound q).trans ((A.isolated q).source_precision sign j)
    have hcost : Real.exp (A.costExponent * Real.exp z.re) ≤ ((A.isolated q).source sign j).cost z :=
      A.cost_growth q sign j z hz_side hz_left hnz
    have hp1 : 0 ≤ A.precision := le_of_lt A.precision_positive
    have hc1 : 0 ≤ Real.exp (A.costExponent * Real.exp z.re) := le_of_lt (Real.exp_pos _)
    have hmul : A.precision * Real.exp (A.costExponent * Real.exp z.re) ≤
        ((A.isolated q).source sign j).precision * ((A.isolated q).source sign j).cost z :=
      mul_le_mul hprec hcost hc1 (le_trans hp1 hprec)
    have hneg : -((A.isolated q).source sign j).precision * ((A.isolated q).source sign j).cost z ≤
        -A.precision * Real.exp (A.costExponent * Real.exp z.re) := by
      rw [neg_mul, neg_mul]
      exact neg_le_neg hmul
    have hexp_le : Real.exp (-((A.isolated q).source sign j).precision * ((A.isolated q).source sign j).cost z) ≤
        Real.exp (-A.precision * Real.exp (A.costExponent * Real.exp z.re)) :=
      Real.exp_le_exp.mpr hneg
    have h2 : 0 ≤ Real.exp (-((A.isolated q).source sign j).precision * ((A.isolated q).source sign j).cost z) :=
      le_of_lt (Real.exp_pos _)
    have hterm_le : ((A.isolated q).source sign j).prefactor *
        Real.exp (-((A.isolated q).source sign j).precision * ((A.isolated q).source sign j).cost z) ≤
        A.bound * Real.exp (-A.precision * Real.exp (A.costExponent * Real.exp z.re)) :=
      mul_le_mul hpref hexp_le h2 (le_of_lt A.bound_positive)
    have hK := exp_neg_ge_helper A.precision A.costExponent z.re A.precision_positive A.costExponent_positive
    have hfinal : A.bound * Real.exp (-A.precision * Real.exp (A.costExponent * Real.exp z.re)) ≤
        A.bound * (1 / (A.precision * A.costExponent * Real.exp 1)) * Real.exp (-z.re) := by
      calc A.bound * Real.exp (-A.precision * Real.exp (A.costExponent * Real.exp z.re))
        _ ≤ A.bound * ((1 / (A.precision * A.costExponent * Real.exp 1)) * Real.exp (-z.re)) :=
          mul_le_mul_of_nonneg_left hK (le_of_lt A.bound_positive)
        _ = A.bound * (1 / (A.precision * A.costExponent * Real.exp 1)) * Real.exp (-z.re) := by ring
    exact hest.trans (hterm_le.trans hfinal)

/-- One exponential envelope for the actual defects of all glued terminal values of the
family. Source: 03-separation.tex:337–377,1128–1147. -/
theorem terminalFamily_source_envelope (A : ControlledTerminalFamily V p ell a last) :
    ∃ M : ℝ, 0 < M ∧ ∀ q z, z ∈ A.domain q →
      ‖pathDefect (A.value q) z‖ ≤ M * Real.exp (-z.re) := by
  set K := 1 / (A.precision * A.costExponent * Real.exp 1)
  set M := (A.sourceCount + 1 : ℝ) * A.bound * K + 1
  refine ⟨M, ?_, ?_⟩
  · have hK_pos : 0 < K := by
      have h1 : 0 < A.precision * A.costExponent * Real.exp 1 :=
        mul_pos (mul_pos A.precision_positive A.costExponent_positive) (Real.exp_pos 1)
      exact one_div_pos.mpr h1
    have hsc_nonneg : 0 ≤ (A.sourceCount : ℝ) := Nat.cast_nonneg _
    have hsc_pos : 0 < (A.sourceCount : ℝ) + 1 := by linarith
    have hM_pos : 0 < (A.sourceCount + 1 : ℝ) * A.bound * K :=
      mul_pos (mul_pos hsc_pos A.bound_positive) hK_pos
    linarith
  · intro q z hz
    obtain ⟨⟨sign, hz_side⟩, hz_left⟩ := hz
    have hz_coupled : z ∈ terminalCoupledDomain (A.isolated q).narrowing.geometry sign p := hz_side.1
    have hz_left_I : (A.isolated q).left < z.re := (A.left_after q).trans hz_left
    have hloc : A.value q =ᶠ[𝓝 z] (A.isolated q).value sign :=
      terminalFamily_value_local A q sign z hz_coupled
    have hdefect1 : pathDefect (A.value q) z = pathDefect ((A.isolated q).value sign) z :=
      pathDefect_congr hloc
    have hdefect2 : pathDefect ((A.isolated q).value sign) z =
        fderiv ℝ ((A.isolated q).value sign) z Complex.I - Complex.I * fderiv ℝ ((A.isolated q).value sign) z 1 := rfl
    have hdefect3 : fderiv ℝ ((A.isolated q).value sign) z Complex.I - Complex.I * fderiv ℝ ((A.isolated q).value sign) z 1 =
        ∑ j, ((A.isolated q).source sign j).value z :=
      (A.isolated q).exact_defect sign z hz_coupled hz_left_I
    have hdefect : pathDefect (A.value q) z = ∑ j, ((A.isolated q).source sign j).value z :=
      hdefect1.trans (hdefect2.trans hdefect3)
    rw [hdefect]
    have hnorm_le : ‖∑ j, ((A.isolated q).source sign j).value z‖ ≤
        ∑ j, ‖((A.isolated q).source sign j).value z‖ := norm_sum_le _ _
    have hK_pos : 0 < K := by
      have h1 : 0 < A.precision * A.costExponent * Real.exp 1 :=
        mul_pos (mul_pos A.precision_positive A.costExponent_positive) (Real.exp_pos 1)
      exact one_div_pos.mpr h1
    have hK_nonneg : 0 ≤ A.bound * K * Real.exp (-z.re) := by
      have h1 : 0 ≤ A.bound := le_of_lt A.bound_positive
      have h2 : 0 ≤ K := le_of_lt hK_pos
      have h3 : 0 ≤ Real.exp (-z.re) := le_of_lt (Real.exp_pos (-z.re))
      exact mul_nonneg (mul_nonneg h1 h2) h3
    have hterm_bound : ∀ j : Fin ((A.isolated q).next.coupled.packet () sign).sourceCount,
        ‖((A.isolated q).source sign j).value z‖ ≤ A.bound * K * Real.exp (-z.re) := by
      intro j
      exact norm_source_term_le A q sign j z hz_side hz_left
    have hsum_le : (∑ j : Fin ((A.isolated q).next.coupled.packet () sign).sourceCount,
        ‖((A.isolated q).source sign j).value z‖) ≤
        (((A.isolated q).next.coupled.packet () sign).sourceCount : ℝ) * (A.bound * K * Real.exp (-z.re)) := by
      have h1 : (∑ j, ‖((A.isolated q).source sign j).value z‖) ≤
          ∑ j, (A.bound * K * Real.exp (-z.re)) :=
        Finset.sum_le_sum (fun j _ => hterm_bound j)
      have h2 : (∑ j : Fin ((A.isolated q).next.coupled.packet () sign).sourceCount,
          (A.bound * K * Real.exp (-z.re))) =
          (((A.isolated q).next.coupled.packet () sign).sourceCount : ℝ) * (A.bound * K * Real.exp (-z.re)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact h1.trans_eq h2
    have hcount_le : (((A.isolated q).next.coupled.packet () sign).sourceCount : ℝ) ≤ (A.sourceCount : ℝ) :=
      Nat.cast_le.mpr (A.source_count q sign)
    have hbound_count : (((A.isolated q).next.coupled.packet () sign).sourceCount : ℝ) *
        (A.bound * K * Real.exp (-z.re)) ≤
        (A.sourceCount : ℝ) * (A.bound * K * Real.exp (-z.re)) :=
      mul_le_mul_of_nonneg_right hcount_le hK_nonneg
    have hM_step : (A.sourceCount : ℝ) * (A.bound * K * Real.exp (-z.re)) ≤
        M * Real.exp (-z.re) := by
      have hM_le : (A.sourceCount : ℝ) * A.bound * K ≤ M := by
        dsimp [M]
        have h1 : (A.sourceCount + 1 : ℝ) * A.bound * K =
            (A.sourceCount : ℝ) * A.bound * K + A.bound * K := by ring
        rw [h1]
        have h2 : 0 ≤ A.bound * K := mul_nonneg (le_of_lt A.bound_positive) (le_of_lt hK_pos)
        linarith
      calc (A.sourceCount : ℝ) * (A.bound * K * Real.exp (-z.re))
        _ = ((A.sourceCount : ℝ) * A.bound * K) * Real.exp (-z.re) := by ring
        _ ≤ M * Real.exp (-z.re) :=
          mul_le_mul_of_nonneg_right hM_le (le_of_lt (Real.exp_pos (-z.re)))
    exact hnorm_le.trans (hsum_le.trans (hbound_count.trans hM_step))

end Hilbert16.Separation
