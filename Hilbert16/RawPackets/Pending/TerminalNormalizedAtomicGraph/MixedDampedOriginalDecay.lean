import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedCutProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIndependentForcing
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ScalarTwoEndpointDecay
import Hilbert16.TerminalAnnuli.MixedField
/-! # Actual damped mixed trajectories decay inside their original room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- The actual original working-state bound and structural forcing
give a ratio-independent decay estimate at every physical time. The
state is never assumed to enter a smaller source room in this proof.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029. -/
theorem mixed_damped_original_decay {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) :
    ∃ r D : ℝ, 0 < r ∧ r < S.stateRadius ∧ 0 ≤ D ∧
      (∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t| ≤ r) ∧
      ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1,
        |K.solution x t| ≤ r*Real.exp (-(C.layout x).2.1*(t/2))+
          D*(Real.exp (-S.fastLower*(C.layout x).1*(t/2))+
            Real.exp (-S.fastLower*(C.layout x).1*(1-t))) := by
  obtain ⟨ρ,r,hρ,hρS,hr,hrS,hw⟩ := working
  have hs : ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t| ≤ r := by
    intro x hx t ht
    simpa only [S.damped_center hdamp,sub_zero] using (hw x hx t ht).2.2
  obtain ⟨M,hM,hm⟩ := mixed_independent_forcing_linear_bound C r hrS
  let H := M*C.amplitude
  have hH : 0 ≤ H := mul_nonneg hM C.amplitude_positive.le
  refine ⟨r,H/S.fastLower,hr,hrS,div_nonneg hH S.fastLower_positive.le,hs,?_⟩
  intro x hx t ht
  obtain ⟨hL,hW,_,hl,hd,_,_,he,hh,_,hη⟩ := (C.admitted x).mp hx
  let forcing := fun s : ℝ => (C.layout x).1*S.field.realValue
    (Fin.append (Fin.append (Fin.append
      (mixedProfiles S.left (C.layout x).1 (C.layout x).2.1 s (C.layout x).2.2.1)
      (mixedProfiles S.right (C.layout x).1 (C.layout x).2.1 (1-s) (C.layout x).2.2.2.1))
      (fun _ : Fin 1 => K.solution x s)) (C.layout x).2.2.2.2.2)
  have hderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (K.solution x) (-(C.layout x).2.1*K.solution x s+forcing s) s := by
    have hf := C.field_identity x s (K.solution x s) (K.solution_room x hx s hs) hx
    simpa only [hf,hdamp,ite_true,forcing] using K.solution_derivative x hx s hs
  have hf (s : ℝ) (hst : s ∈ Icc (0 : ℝ) 1) :
      |forcing s| ≤ H*(C.layout x).1*(Real.exp (-S.fastLower*(C.layout x).1*s)+
        Real.exp (-S.fastLower*(C.layout x).1*(1-s))) := by
    let e := mixedProfiles S.left (C.layout x).1 (C.layout x).2.1 s (C.layout x).2.2.1
    let d := mixedProfiles S.right (C.layout x).1 (C.layout x).2.1 (1-s) (C.layout x).2.2.2.1
    have hn₁ : ‖e‖ ≤ C.amplitude := (mixedProfiles_norm_le _ _ _ _ s hst.1 hL hl).trans he.le
    have hn₂ : ‖d‖ ≤ C.amplitude :=
      (mixedProfiles_norm_le _ _ _ _ (1-s) (by linarith [hst.2]) hL hd).trans hh.le
    have hz : |K.solution x s-S.stateCenter| ≤ r := (hw x hx s hst).2.2
    have hb := hm e d _ _ hn₁ hn₂ hη.le hz
    have rates := mixed_damped_rate_lower S hdamp ((C.layout x).2.1/(C.layout x).1)
    have profile (R : MixedRateList) (v : Space R.count) (u : ℝ)
        (hu : 0 ≤ u) (hv : ‖v‖ ≤ C.amplitude) (rates : ∀ j, S.fastLower ≤ R.rate ((C.layout x).2.1/(C.layout x).1) j) :
        ‖mixedProfiles R (C.layout x).1 (C.layout x).2.1 u v‖ ≤
          C.amplitude*Real.exp (-S.fastLower*(C.layout x).1*u) := by
      have hb := mixedProfiles_norm_of_elapsed_action R (C.layout x).1 (C.layout x).2.1 u
        ((C.layout x).1*u) S.fastLower v (mul_nonneg hL.le hu)
        S.fastLower_positive.le rates le_rfl
      have heq : -S.fastLower*((C.layout x).1*u) = -S.fastLower*(C.layout x).1*u := by ring
      rw [heq] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right hv (Real.exp_nonneg _))
    have hedecay := profile S.left _ s hst.1 he.le rates.1
    have hddecay := profile S.right _ (1-s) (by linarith [hst.2]) hh.le rates.2
    change ‖e‖ ≤ C.amplitude*Real.exp (-S.fastLower*(C.layout x).1*s) at hedecay
    change ‖d‖ ≤ C.amplitude*Real.exp (-S.fastLower*(C.layout x).1*(1-s)) at hddecay
    calc
      |forcing s| = (C.layout x).1*|S.field.realValue
        (Fin.append (Fin.append (Fin.append e d) (fun _ : Fin 1 => K.solution x s))
          (C.layout x).2.2.2.2.2)| := by
            dsimp only [forcing,e,d]
            rw [abs_mul]
            congr 1
            exact abs_of_pos hL
      _ ≤ (C.layout x).1*(M*(‖e‖+‖d‖)) := mul_le_mul_of_nonneg_left hb hL.le
      _ ≤ _ := by
        dsimp only [H]
        calc
          (C.layout x).1*(M*(‖e‖+‖d‖)) = ((C.layout x).1*M)*(‖e‖+‖d‖) := by ring
          _ ≤ ((C.layout x).1*M)*(C.amplitude*Real.exp (-S.fastLower*(C.layout x).1*s)+
              C.amplitude*Real.exp (-S.fastLower*(C.layout x).1*(1-s))) :=
            mul_le_mul_of_nonneg_left (add_le_add hedecay hddecay) (mul_nonneg hL.le hM)
          _ = _ := by ring
  exact scalar_two_endpoint_decay (K.solution x) forcing (C.layout x).1 (C.layout x).2.1
    S.fastLower H r hL hW S.fastLower_positive hH hr.le hderiv (hs x hx) hf t ht

end Hilbert16.RawPackets
