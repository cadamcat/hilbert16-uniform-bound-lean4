import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIndependentFastForcing
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ScalarInteriorDisplacement
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedSchwarz
/-! # Actual undamped mixed trajectories are flat in the interior -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- Only the fast mask decays; independent nonfast profiles remain intact. -/
theorem mixedFastProfiles_norm_of_elapsed_action (R : MixedRateList) (L W t A k : ℝ)
    (e : Space R.count) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (rates : ∀ j ∈ R.fast, k ≤ R.rate (W/L) j) (elapsed : A ≤ L*t) :
    ‖fastMask R (mixedProfiles R L W t e)‖ ≤ ‖e‖*Real.exp (-k*A) := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).mpr
  intro j
  by_cases hj : j ∈ R.fast
  · have hh : k*A ≤ R.rate (W/L) j*(L*t) :=
      mul_le_mul (rates j hj) elapsed hA (hk.trans (rates j hj))
    have hexp : Real.exp (-R.rate (W/L) j*L*t) ≤ Real.exp (-k*A) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hh]
    simp only [fastMask,hj,ite_true,mixedProfiles,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm e j)
        (Real.exp_nonneg _))
  · simp only [fastMask,hj,ite_false,norm_zero]
    positivity

/-- Structural fast-layer vanishing bounds the actual original derivative
on the complete independent admitted domain. Slow layers need no limiting
rate bound beyond the original positive-rate guard.
Source: 08-mixed.tex:24–39,285–292; 10-terminal.tex:973–1029. -/
theorem mixed_undamped_original_derivative_bound {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = false)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) :
    ∃ r H : ℝ, 0 < r ∧ r < S.stateRadius ∧ 0 ≤ H ∧
      (∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t-S.stateCenter| ≤ r) ∧
      ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (K.solution x) (K.field (x,t,K.solution x t)) t ∧
        |K.field (x,t,K.solution x t)| ≤ H*(C.layout x).1*
          (Real.exp (-(S.fastLower/2)*(C.layout x).1*t)+
            Real.exp (-(S.fastLower/2)*(C.layout x).1*(1-t))) := by
  obtain ⟨ρ,r,hρ,hρS,hr,hrS,hw⟩ := working
  obtain ⟨M,hM,hm⟩ := mixed_independent_fast_forcing_linear_bound C r hrS
  let H := M*C.amplitude
  have hH : 0 ≤ H := mul_nonneg hM C.amplitude_positive.le
  refine ⟨r,H,hr,hrS,hH,(fun x hx t ht => (hw x hx t ht).2.2),?_⟩
  intro x hx t ht
  obtain ⟨hL,hW,_,hl,hd,_,_,he,hh,_,hη⟩ := (C.admitted x).mp hx
  let forcing := fun s : ℝ => (C.layout x).1*S.field.realValue
    (Fin.append (Fin.append (Fin.append
      (mixedProfiles S.left (C.layout x).1 (C.layout x).2.1 s (C.layout x).2.2.1)
      (mixedProfiles S.right (C.layout x).1 (C.layout x).2.1 (1-s) (C.layout x).2.2.2.1))
      (fun _ : Fin 1 => K.solution x s)) (C.layout x).2.2.2.2.2)
  have hf (s : ℝ) (hst : s ∈ Icc (0 : ℝ) 1) :
      |forcing s| ≤ H*(C.layout x).1*(Real.exp (-(S.fastLower/2)*(C.layout x).1*s)+
        Real.exp (-(S.fastLower/2)*(C.layout x).1*(1-s))) := by
    let e := mixedProfiles S.left (C.layout x).1 (C.layout x).2.1 s (C.layout x).2.2.1
    let d := mixedProfiles S.right (C.layout x).1 (C.layout x).2.1 (1-s) (C.layout x).2.2.2.1
    have hn₁ : ‖e‖ ≤ C.amplitude := (mixedProfiles_norm_le _ _ _ _ s hst.1 hL hl).trans he.le
    have hn₂ : ‖d‖ ≤ C.amplitude :=
      (mixedProfiles_norm_le _ _ _ _ (1-s) (by linarith [hst.2]) hL hd).trans hh.le
    have hz : |K.solution x s-S.stateCenter| ≤ r := (hw x hx s hst).2.2
    have hb := hm e d _ _ hn₁ hn₂ hη.le hz
    have profile (R : MixedRateList) (v : Space R.count) (u : ℝ)
        (hu : 0 ≤ u) (hv : ‖v‖ ≤ C.amplitude)
        (rates : ∀ j ∈ R.fast, S.fastLower/2 < R.rate ((C.layout x).2.1/(C.layout x).1) j) :
        ‖fastMask R (mixedProfiles R (C.layout x).1 (C.layout x).2.1 u v)‖ ≤
          C.amplitude*Real.exp (-(S.fastLower/2)*(C.layout x).1*u) := by
      have hb := mixedFastProfiles_norm_of_elapsed_action R (C.layout x).1 (C.layout x).2.1 u
        ((C.layout x).1*u) (S.fastLower/2) v (mul_nonneg hL.le hu)
        (half_pos S.fastLower_positive).le (fun j hj => (rates j hj).le) le_rfl
      have heq : -(S.fastLower/2)*((C.layout x).1*u) = -(S.fastLower/2)*(C.layout x).1*u := by ring
      rw [heq] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right hv (Real.exp_nonneg _))
    have hedecay := profile S.left _ s hst.1 he.le
      (((C.admitted x).mp hx).2.2.2.2.2.1)
    have hddecay := profile S.right _ (1-s) (by linarith [hst.2]) hh.le
      (((C.admitted x).mp hx).2.2.2.2.2.2.1)
    change ‖fastMask S.left e‖ ≤ C.amplitude*Real.exp (-(S.fastLower/2)*(C.layout x).1*s) at hedecay
    change ‖fastMask S.right d‖ ≤ C.amplitude*Real.exp (-(S.fastLower/2)*(C.layout x).1*(1-s)) at hddecay
    calc
      |forcing s| = (C.layout x).1*|S.field.realValue
        (Fin.append (Fin.append (Fin.append e d) (fun _ : Fin 1 => K.solution x s))
          (C.layout x).2.2.2.2.2)| := by
            dsimp only [forcing,e,d]
            rw [abs_mul]
            congr 1
            exact abs_of_pos hL
      _ ≤ (C.layout x).1*(M*(‖fastMask S.left e‖+‖fastMask S.right d‖)) := mul_le_mul_of_nonneg_left hb hL.le
      _ ≤ _ := by
        dsimp only [H]
        calc
          (C.layout x).1*(M*(‖fastMask S.left e‖+‖fastMask S.right d‖)) = ((C.layout x).1*M)*(‖fastMask S.left e‖+‖fastMask S.right d‖) := by ring
          _ ≤ ((C.layout x).1*M)*(C.amplitude*Real.exp (-(S.fastLower/2)*(C.layout x).1*s)+
              C.amplitude*Real.exp (-(S.fastLower/2)*(C.layout x).1*(1-s))) :=
            mul_le_mul_of_nonneg_left (add_le_add hedecay hddecay) (mul_nonneg hL.le hM)
          _ = _ := by ring
  have hfield := C.field_identity x t (K.solution x t) (K.solution_room x hx t ht) hx
  have hderiv := K.solution_derivative x hx t ht
  rw [hfield] at hderiv
  refine ⟨K.solution_derivative x hx t ht,?_⟩
  simpa only [hfield,hdamp,Bool.false_eq_true,ite_false,zero_add,forcing] using hf t ht

/-- The actual old undamped trajectory is uniformly flat away from its
fast endpoint layers. Nonfast rates may approach zero.
Source: 08-mixed.tex:24–39,285–292; 10-terminal.tex:973–1029. -/
theorem mixed_undamped_original_interior_displacement {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = false)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) :
    ∃ r D : ℝ, 0 < r ∧ r < S.stateRadius ∧ 0 ≤ D ∧
      (∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t-S.stateCenter| ≤ r) ∧
      ∀ x ∈ K.domain, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        |K.solution x t-K.solution x s| ≤
          D*(Real.exp (-(S.fastLower/2)*(C.layout x).1*s)+
            Real.exp (-(S.fastLower/2)*(C.layout x).1*(1-t))) := by
  obtain ⟨r,H,hr,hrS,hH,hstate,hderiv⟩ := mixed_undamped_original_derivative_bound C hdamp working
  refine ⟨r,H/(S.fastLower/2),hr,hrS,div_nonneg hH (half_pos S.fastLower_positive).le,hstate,?_⟩
  intro x hx s t hs hst ht
  exact scalar_two_endpoint_displacement (K.solution x) (fun u => K.field (x,u,K.solution x u))
    (C.layout x).1 (S.fastLower/2) H (half_pos S.fastLower_positive) hH
    (fun u hu => K.solution_derivative x hx u hu) (fun u hu => (hderiv x hx u hu).2) s t hs hst ht

end Hilbert16.RawPackets
