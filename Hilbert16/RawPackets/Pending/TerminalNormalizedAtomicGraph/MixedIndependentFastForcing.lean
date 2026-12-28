import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIndependentForcing
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedSchwarz
import Hilbert16.TerminalModels.StableRealField
/-! # Compact fast-layer bounds for the independent mixed forcing -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- Erasing only the designated fast coordinates preserves every slow
profile. Structural vanishing and compact Lipschitz control then bound
the forcing by the two fast masks, without a half-radius restriction.
Source: 08-mixed.tex:8–39; 10-terminal.tex:973–1029. -/
theorem mixed_independent_fast_forcing_linear_bound {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (r : ℝ) (hrS : r < S.stateRadius) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (e : Space S.left.count) (d : Space S.right.count)
      (η : Space S.ordinaryDimension) (z : ℝ),
      ‖e‖ ≤ C.amplitude → ‖d‖ ≤ C.amplitude →
      ‖η-S.parameterCenter‖ ≤ C.parameterSlack → |z-S.stateCenter| ≤ r →
      |S.field.realValue (Fin.append (Fin.append (Fin.append e d) (fun _ : Fin 1 => z)) η)| ≤
        M*(‖fastMask S.left e‖+‖fastMask S.right d‖) := by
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
  let e₀ := e-fastMask S.left e
  let d₀ := d-fastMask S.right d
  have erase_le (R : MixedRateList) (v : Space R.count) : ‖v-fastMask R v‖ ≤ ‖v‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    by_cases hj : j ∈ R.fast
    · simp [fastMask,hj]
    · simpa only [Pi.sub_apply,fastMask,hj,ite_false,sub_zero] using norm_le_pi_norm v j
  have hm₀ := hmem e₀ d₀ η z ((erase_le S.left e).trans he)
    ((erase_le S.right d).trans hd) hη hz
  have hzero : mixedIndependentForcing S (w e₀ d₀ η z) = 0 := by
    rw [hvalue]
    have hzC : ‖(z : ℂ)-(S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hz.trans_lt hrS
    have hηC : ‖complexify η-complexify S.parameterCenter‖ < S.parameterRadius := by
      rw [Hilbert16.TerminalModels.norm_complexify_sub]
      exact hη.trans_lt C.parameterSlack_small
    have hzfast (R : MixedRateList) (v : Space R.count) (j : Fin R.count) (hj : j ∈ R.fast) :
        complexify (v-fastMask R v) j = 0 := by simp [complexify,fastMask,hj]
    have heC : ‖complexify e₀‖ < S.profileRadius := by
      rw [norm_complexify]; exact ((erase_le S.left e).trans he).trans_lt C.amplitude_small
    have hdC : ‖complexify d₀‖ < S.profileRadius := by
      rw [norm_complexify]; exact ((erase_le S.right d).trans hd).trans_lt C.amplitude_small
    have h := S.fast_vanishing (complexify e₀) (complexify d₀) (z : ℂ) (complexify η)
      heC hdC hzC hηC (hzfast S.left e) (hzfast S.right d)
    change (S.field.value (complexify _)).re = 0
    rw [complexify_append,complexify_append,complexify_append]
    change (S.field.value (Fin.append (Fin.append (Fin.append (complexify e₀) (complexify d₀))
      (fun _ : Fin 1 => (z : ℂ))) (complexify η))).re = 0
    exact congrArg Complex.re h
  have hdist : dist (w e d η z) (w e₀ d₀ η z) ≤
      ‖fastMask S.left e‖+‖fastMask S.right d‖ := by
    have heq : dist e e₀ = ‖fastMask S.left e‖ := by
      rw [dist_eq_norm]; simp only [e₀,sub_sub_cancel]
    have hdq : dist d d₀ = ‖fastMask S.right d‖ := by
      rw [dist_eq_norm]; simp only [d₀,sub_sub_cancel]
    simp only [w,Prod.dist_eq,dist_self,heq,hdq,max_le_iff]
    repeat' constructor
    all_goals first | exact add_nonneg (norm_nonneg _) (norm_nonneg _) |
      exact le_add_of_nonneg_right (norm_nonneg _) |
      exact le_add_of_nonneg_left (norm_nonneg _)
  have hb := (hM.dist_le_mul _ hm _ hm₀).trans
    (mul_le_mul_of_nonneg_left hdist M.coe_nonneg)
  simpa only [hzero,dist_zero_right,Real.norm_eq_abs,hvalue] using hb

end Hilbert16.RawPackets
