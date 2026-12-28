import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.StableRealField
/-! # Compact bounds for the independent mixed forcing -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

def mixedIndependentForcing (S : MixedSpec) (w : MixedFinitePoint S) : ℝ :=
  S.field.realValue (mixedFiniteArgument S w)

theorem mixedIndependentForcing_analytic (S : MixedSpec) :
    AnalyticOnNhd ℝ (mixedIndependentForcing S) (mixedFiniteDomain S) := by
  intro w hw
  exact (bounded_field_real_analytic S.field _ hw).comp (mixedFiniteArgument_analytic S w)

/-- Compact profile and state subboxes give a Lipschitz constant for
the forcing itself. No half-radius restriction on the amplitudes is
needed. Source: 08-mixed.tex:18–39; 10-terminal.tex:973–1029. -/
theorem mixedIndependentForcing_lipschitz (S : MixedSpec) (α σ r : ℝ)
    (hα : α < S.profileRadius) (hσ : σ < S.parameterRadius) (hr : r < S.stateRadius) :
    ∃ M, LipschitzOnWith M (mixedIndependentForcing S)
      (mixedFiniteParameterBox S 0 0 α 0 σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) := by
  have ha := (mixedIndependentForcing_analytic S).mono
    (mixedFiniteBox_subset S 0 0 α 0 σ r hα hσ hr)
  exact (show ContDiffOn ℝ 1 (mixedIndependentForcing S) _ from
    fun w hw => (ha w hw).contDiffAt.contDiffWithinAt).exists_lipschitzOnWith (by norm_num)
    ((mixedFiniteParameterBox_convex S 0 0 α 0 σ).prod
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-r) r)))
    ((mixedFiniteParameterBox_compact S 0 0 α 0 σ).prod
      (isCompact_Icc.prod isCompact_Icc))

/-- Structural vanishing at zero profiles converts compact Lipschitz
control into a linear bound in both independent profile norms.
Source: 08-mixed.tex:8–39; 10-terminal.tex:973–1029. -/
theorem mixed_independent_forcing_linear_bound {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (r : ℝ) (hrS : r < S.stateRadius) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (e : Space S.left.count) (d : Space S.right.count)
      (η : Space S.ordinaryDimension) (z : ℝ),
      ‖e‖ ≤ C.amplitude → ‖d‖ ≤ C.amplitude →
      ‖η-S.parameterCenter‖ ≤ C.parameterSlack → |z-S.stateCenter| ≤ r →
      |S.field.realValue (Fin.append (Fin.append (Fin.append e d) (fun _ : Fin 1 => z)) η)| ≤
        M*(‖e‖+‖d‖) := by
  obtain ⟨M,hM⟩ := mixedIndependentForcing_lipschitz S C.amplitude C.parameterSlack r
    C.amplitude_small C.parameterSlack_small hrS
  let w : Space S.left.count → Space S.right.count → Space S.ordinaryDimension → ℝ →
      MixedFinitePoint S := fun (e : Space S.left.count) (d : Space S.right.count)
    (η : Space S.ordinaryDimension) (z : ℝ) =>
      (((0,0,e,d,S.stateCenter,η) : MixedFiniteParameters S),0,z-S.stateCenter)
  have hmem (e : Space S.left.count) (d : Space S.right.count)
      (η : Space S.ordinaryDimension) (z : ℝ)
      (he : ‖e‖ ≤ C.amplitude) (hd : ‖d‖ ≤ C.amplitude)
      (hη : ‖η-S.parameterCenter‖ ≤ C.parameterSlack) (hz : |z-S.stateCenter| ≤ r) :
      w e d η z ∈ mixedFiniteParameterBox S 0 0 C.amplitude 0 C.parameterSlack ×ˢ
        Icc (0 : ℝ) 1 ×ˢ Icc (-r) r := by
    refine ⟨⟨⟨by simp [w],by simp [w],?_,?_,by simp [w],?_⟩,?_,?_⟩,by norm_num [w],abs_le.mp hz⟩
    · simpa only [w,mem_closedBall,dist_zero_right] using he
    · simpa only [w,mem_closedBall,dist_zero_right] using hd
    · simpa only [w,mem_closedBall,dist_eq_norm] using hη
    · intro j; simp [mixedFiniteRateConstraints,w]
    · intro j; simp [mixedFiniteRateConstraints,w]
  have hvalue (e : Space S.left.count) (d : Space S.right.count)
      (η : Space S.ordinaryDimension) (z : ℝ) :
      mixedIndependentForcing S (w e d η z) =
        S.field.realValue (Fin.append (Fin.append (Fin.append e d) (fun _ : Fin 1 => z)) η) := by
    have hp (R : MixedRateList) (s : ℝ) (v : Space R.count) :
        mixedFiniteProfiles R 0 0 s v = v := by
      ext j
      simp [mixedFiniteProfiles]
    dsimp only [mixedIndependentForcing,mixedFiniteArgument,w]
    rw [hp,hp]
    simp only [sub_add_cancel]
  refine ⟨M,M.coe_nonneg,?_⟩
  intro e d η z he hd hη hz
  have hm := hmem e d η z he hd hη hz
  have hm₀ := hmem 0 0 η z (by simpa using C.amplitude_positive.le)
    (by simpa using C.amplitude_positive.le) hη hz
  have hzero : mixedIndependentForcing S (w 0 0 η z) = 0 := by
    rw [hvalue]
    have hzC : ‖(z : ℂ)-(S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hz.trans_lt hrS
    have hηC : ‖complexify η-complexify S.parameterCenter‖ < S.parameterRadius := by
      rw [Hilbert16.TerminalModels.norm_complexify_sub]
      exact hη.trans_lt C.parameterSlack_small
    have h := S.fast_vanishing 0 0 (z : ℂ) (complexify η)
      (by simpa using S.profileRadius_positive) (by simpa using S.profileRadius_positive)
      hzC hηC (by simp) (by simp)
    change (S.field.value (complexify _)).re = 0
    rw [complexify_append,complexify_append,complexify_append]
    change (S.field.value (Fin.append (Fin.append (Fin.append 0 0)
      (fun _ : Fin 1 => (z : ℂ))) (complexify η))).re = 0
    exact congrArg Complex.re h
  have hdist : dist (w e d η z) (w 0 0 η z) ≤ ‖e‖+‖d‖ := by
    simp only [w,Prod.dist_eq,dist_self,dist_zero_right,max_le_iff]
    repeat' constructor
    all_goals first | exact add_nonneg (norm_nonneg _) (norm_nonneg _) |
      exact le_add_of_nonneg_right (norm_nonneg _) |
      exact le_add_of_nonneg_left (norm_nonneg _)
  have hb := (hM.dist_le_mul _ hm _ hm₀).trans
    (mul_le_mul_of_nonneg_left hdist M.coe_nonneg)
  simpa only [hzero,dist_zero_right,Real.norm_eq_abs,hvalue] using hb

end Hilbert16.RawPackets
