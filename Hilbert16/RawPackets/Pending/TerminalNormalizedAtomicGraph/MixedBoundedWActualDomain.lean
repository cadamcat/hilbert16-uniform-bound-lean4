import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWHolomorphic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.StableRealField
/-! # Original trajectory admission in the broad bounded-clock gauge domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

/-- Every original admitted trajectory lies in the broad independent
gauge domain. This uses the old state radius and does not require entry
into a newly chosen small product room.
Source: 10-terminal.tex:973–1029,1085–1105. -/
theorem mixedBoundedWActualArguments_domain {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (rates : MixedBoundedWRateData S) (v : ℝ)
    (x : Space a) (hx : x ∈ K.domain) (t z : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : |z-S.stateCenter| < S.stateRadius) :
    complexify (mixedBoundedWActualArguments C v x t z) ∈ mixedBoundedWDomain S v := by
  obtain ⟨hL,hW,_,hl,hr,_,_,he,hd,_,hη⟩ := (C.admitted x).mp hx
  have hroom (E : Space S.left.count) (H : Space S.right.count)
      (hE : ‖E‖ < S.profileRadius) (hH : ‖H‖ < S.profileRadius) :
      complexify (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z))
        (C.layout x).2.2.2.2.2) ∈ S.field.domain := by
    rw [complexify_append, complexify_append, complexify_append]
    apply S.larger_room
    · rwa [Hilbert16.TerminalModels.norm_complexify]
    · rwa [Hilbert16.TerminalModels.norm_complexify]
    · have hdiff : (⟨z, 0⟩ : ℂ) - (S.stateCenter : ℂ) = ((z-S.stateCenter : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
      exact hz
    · rw [norm_complexify_sub]
      exact hη.trans C.parameterSlack_small
  constructor
  · rw [mixedBoundedWSourceArgument_complexify, mixedBoundedWActualArguments_source C rates v x hx]
    exact hroom _ _
      ((mixedProfiles_norm_le _ _ _ _ _ ht.1 hL hl).trans_lt (he.trans C.amplitude_small))
      ((mixedProfiles_norm_le _ _ _ _ _ (sub_nonneg.mpr ht.2) hL hr).trans_lt (hd.trans C.amplitude_small))
  · rw [mixedBoundedWSourceArgument_complexify, mixedBoundedWActualArguments,
      mixedBoundedWParameters, mixedBoundedWSourceArgument_pack]
    simp only [ite_true]
    rw [show v + ((if S.damped then Real.exp ((C.layout x).2.1*t) else 1)*z-v) =
      (if S.damped then Real.exp ((C.layout x).2.1*t) else 1)*z by ring,
      mixedBoundedWGauge_inverse]
    exact hroom _ _
      ((mixedBoundedWProfiles_pure_norm _ _ _ _ hW.le ht.1
        (fun j => (rates.1 j).1) (fun j => (rates.1 j).2)).trans_lt (he.trans C.amplitude_small))
      ((mixedBoundedWProfiles_pure_norm _ _ _ _ hW.le (sub_nonneg.mpr ht.2)
        (fun j => (rates.2.1 j).1) (fun j => (rates.2.1 j).2)).trans_lt (hd.trans C.amplitude_small))

end Hilbert16.RawPackets
