import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SourceEscape
import Hilbert16.Separation.TargetComparisons
/-! # Target comparisons at central targets, with the comparison displayed

At central targets the positive proxy barrier is comparable with the outer reference scale from the comparison
`proxyCentralComparison B.comparison = max B.comparison (8 e²)` (`exists_proxy_central_comparisons_explicit`), the
form of `exists_proxy_central_comparisons` with its comparison displayed: it reads the barrier comparison and a number.
Source: `03-separation.tex:529–534, 556–573`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

/-- The comparison of the positive proxy barrier at central targets. -/
noncomputable def proxyCentralComparison (c : ℝ) : ℝ := max c (8 * Real.exp 2)

theorem proxyCentralComparison_pos {c : ℝ} (hc : 0 < c) : 0 < proxyCentralComparison c :=
  lt_max_of_lt_left hc

theorem proxyCentralComparison_mono {c c' : ℝ} (h : c ≤ c') : proxyCentralComparison c ≤ proxyCentralComparison c' :=
  max_le_max h le_rfl

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- At central targets the positive proxy barrier is comparable with the outer reference scale, from the comparison
`proxyCentralComparison B.comparison`. Source: `03-separation.tex:529–534, 556–573`. -/
theorem exists_proxy_central_comparisons_explicit (B : CoupledProxyFamily G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        B.far.threshold.Ready (A.test i).path u) ∧
      ∀ i a, a ∈ centralCoupledTargets B i →
        far.threshold.Ready (A.test i).path a.re →
        (A.test i).path.scale p a.re / proxyCentralComparison B.comparison ≤ B.x i a ∧
          B.x i a ≤ proxyCentralComparison B.comparison * (A.test i).path.scale p a.re := by
  set W' : ℝ := |B.sideWeight| with hW'
  obtain ⟨err, herrBase, herr⟩ := exists_coupled_threshold_error_and_height B.far zero_lt_one
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor err Ub
  set level : ℝ := max 4 (Real.log (8 * W' * (m : ℝ) * Real.exp 4 + 1)) with hlevel
  let far := enlargeCoupledFarThreshold floor level
  refine ⟨far, fun i u h => herrBase i u (hfloorBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  unfold proxyCentralComparison
  intro i a ha hready
  have hdom : a ∈ B.domain i := ha.1
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrErr := hfloorBase i _ hrFloor
  obtain ⟨sign, hsign⟩ := hdom
  have hstart : (A.test i).path.start < a.re :=
    path_start_lt_of_coupledDomain_mem _ ((B.narrowing i).coupled_subset sign hsign)
  have heG : (A.test i).geometry.error.value a.re ≤ 1 := (herr i a.re hrErr
    ((A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign hsign))).1
  have heB : B.error.value a.re ≤ 1 :=
    (hUb a.re (hfloor i a.re hstart.le hrFloor).le).le
  have hdom : a ∈ B.domain i := ha.1
  set fp := (A.test i).path.referenceLog p a.re with hfp
  have hfplevel : level ≤ fp := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hfp4 : 4 ≤ fp := (le_max_left _ _).trans hfplevel
  -- the leading term
  have hwlow := proxy_logarithm_re_lower B le_rfl hdom
  have hwlow' : fp - 2 ≤ (B.logarithm i p a).re := by linarith
  have hSp : B.scale i p a = Complex.exp (B.logarithm i p a) :=
    (B.lifted_identity i p a le_rfl hdom).symm
  have hcos : 1 / 2 ≤ Real.cos (B.logarithm i p a).im := by
    have hπ := Real.pi_pos
    have habs := ha.2
    rw [← Real.cos_abs]
    calc (1 : ℝ) / 2 ≤ Real.cos (Real.pi / 4) := by
          rw [Real.cos_pi_div_four]
          have : (1 : ℝ) < Real.sqrt 2 := by
            rw [show (1 : ℝ) = Real.sqrt 1 by simp]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
      _ ≤ Real.cos |(B.logarithm i p a).im| :=
          Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs
  have hSpre : Real.exp (B.logarithm i p a).re / 2 ≤ (B.scale i p a).re := by
    rw [hSp, Complex.exp_re]
    have := mul_le_mul_of_nonneg_left hcos (Real.exp_pos (B.logarithm i p a).re).le
    linarith
  have hSpnorm : ‖B.scale i p a‖ = Real.exp (B.logarithm i p a).re := by
    rw [hSp, Complex.norm_exp]
  -- the fractional term
  have hwnorm : fp / 2 ≤ ‖B.logarithm i p a‖ :=
    le_trans (by linarith) (hwlow'.trans (Complex.re_le_norm _))
  have hthird : ‖B.scale i p a / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
      Complex.log (B.logarithm i p a))‖ ≤ Real.exp (B.logarithm i p a).re / 4 := by
    have hw1 : 1 ≤ ‖B.logarithm i p a‖ := by linarith
    refine (norm_div_exp_mul_log_le (B.narrowing i).geometry.sidePower_lower hw1).trans ?_
    rw [hSpnorm]
    have hsq : 4 ≤ ‖B.logarithm i p a‖ ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := Real.exp_pos (B.logarithm i p a).re
    nlinarith
  -- the later terms
  have hW0 : 0 ≤ W' := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hgap : ∀ l : Fin m, p < l →
      8 * Real.exp 2 * (W' * (m : ℝ)) * ‖B.scale i l a‖ ≤ Real.exp fp := by
    intro l hpl
    have hup := proxy_logarithm_re_upper B hpl.le hdom
    have hSl : ‖B.scale i l a‖ = Real.exp (B.logarithm i l a).re := by
      rw [← B.lifted_identity i l a hpl.le hdom, Complex.norm_exp]
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p l hpl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    set fl := (A.test i).path.referenceLog l a.re with hfl
    have hlog : Real.log (8 * W' * (m : ℝ) * Real.exp 4 + 1) ≤ fp - fl := by
      have := (le_max_right _ _).trans h
      linarith
    have hpos : 0 < 8 * W' * (m : ℝ) * Real.exp 4 + 1 := by positivity
    have hexp : 8 * W' * (m : ℝ) * Real.exp 4 ≤ Real.exp (fp - fl) := by
      have := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log hpos] at this
      linarith
    have hl : ‖B.scale i l a‖ ≤ Real.exp fl * Real.exp 2 := by
      rw [hSl, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have he4 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
    have hsplit : Real.exp (fp - fl) * Real.exp fl = Real.exp fp := by
      rw [← Real.exp_add]; congr 1; ring
    calc 8 * Real.exp 2 * (W' * (m : ℝ)) * ‖B.scale i l a‖ ≤
        8 * Real.exp 2 * (W' * (m : ℝ)) * (Real.exp fl * Real.exp 2) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 8 * W' * (m : ℝ) * (Real.exp 2 * Real.exp 2) * Real.exp fl := by ring
      _ = 8 * W' * (m : ℝ) * Real.exp 4 * Real.exp fl := by rw [he4]
      _ ≤ Real.exp (fp - fl) * Real.exp fl :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp fp := hsplit
  have hmpos : (0 : ℝ) < m := by have := p.isLt; exact_mod_cast (show 0 < m by omega)
  have hsum : 8 * Real.exp 2 * W' * ∑ l ∈ Finset.univ.filter (p < ·), ‖B.scale i l a‖ ≤
      Real.exp fp := by
    have hS : ∑ l ∈ Finset.univ.filter (p < ·), 8 * Real.exp 2 * (W' * (m : ℝ)) * ‖B.scale i l a‖ ≤
        ∑ _l ∈ Finset.univ.filter (p < ·), Real.exp fp :=
      Finset.sum_le_sum fun l hl => hgap l (Finset.mem_filter.mp hl).2
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hS
    have hcard : ((Finset.univ.filter (p < ·)).card : ℝ) ≤ m := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (p < ·)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hS' : (m : ℝ) * (8 * Real.exp 2 * W' * ∑ l ∈ Finset.univ.filter (p < ·), ‖B.scale i l a‖) ≤
        (m : ℝ) * Real.exp fp := by
      have := mul_le_mul_of_nonneg_right hcard (Real.exp_pos fp).le
      linarith
    exact le_of_mul_le_mul_left hS' hmpos
  -- assemble
  have hW : (B.narrowing i).geometry.sideWeight ≤ W' :=
    (B.side_weight_bound i).trans (le_abs_self _)
  have hW0' : 0 ≤ (B.narrowing i).geometry.sideWeight :=
    (B.narrowing i).geometry.sideWeight_positive.le
  have hlow := re_sub_mul_sum_sub_ge (s := fun l => B.scale i l a) (B.scale i p a)
    (B.scale i p a / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
      Complex.log (B.logarithm i p a))) hW0' (Finset.univ.filter (p < ·))
  have hxdef : B.x i a = (B.scale i p a - ((B.narrowing i).geometry.sideWeight : ℂ) *
      ∑ l ∈ Finset.univ.filter (p < ·), B.scale i l a -
        B.scale i p a / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
          Complex.log (B.logarithm i p a))).re := rfl
  have hsumW : (B.narrowing i).geometry.sideWeight *
      ∑ l ∈ Finset.univ.filter (p < ·), ‖B.scale i l a‖ ≤ Real.exp fp / (8 * Real.exp 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hs0 : 0 ≤ ∑ l ∈ Finset.univ.filter (p < ·), ‖B.scale i l a‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have := mul_le_mul_of_nonneg_right hW hs0
    nlinarith [Real.exp_pos 2]
  have hlead : Real.exp fp / Real.exp 2 ≤ Real.exp (B.logarithm i p a).re := by
    rw [div_le_iff₀ (Real.exp_pos 2), ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hxlow : Real.exp fp / (8 * Real.exp 2) ≤ B.x i a := by
    rw [hxdef]
    refine le_trans ?_ hlow
    have h8 : Real.exp fp / (8 * Real.exp 2) = Real.exp fp / Real.exp 2 / 4 -
        Real.exp fp / (8 * Real.exp 2) := by field_simp; ring
    rw [h8]
    linarith
  have hcomp : 8 * Real.exp 2 ≤ max B.comparison (8 * Real.exp 2) := le_max_right _ _
  constructor
  · change Real.exp fp / max B.comparison (8 * Real.exp 2) ≤ B.x i a
    exact (div_le_div_of_nonneg_left (Real.exp_pos fp).le (by positivity) hcomp).trans hxlow
  · exact (B.barrier_bound i a (subset_closure hdom)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

#print axioms exists_proxy_central_comparisons_explicit

end Hilbert16.CleanRoom
