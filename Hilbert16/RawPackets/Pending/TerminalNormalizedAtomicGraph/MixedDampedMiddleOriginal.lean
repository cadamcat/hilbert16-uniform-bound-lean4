import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Original mixed middle trajectories in the broad analytic field domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

theorem mixedFiniteField_original_domain {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) (hx : x ∈ K.domain) (t z : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : |z| < S.stateRadius) :
    (C.layout x,t,z) ∈ mixedFiniteDomain S := by
  have hb := mixedFiniteParameterBox_original_mem C x hx (C.layout x).1 (C.layout x).2.1 le_rfl le_rfl
  have had := (C.admitted x).mp hx
  exact mixedFiniteField_room S _ t z hb.2.1 hb.2.2
    (had.2.2.2.2.2.2.2.1.trans C.amplitude_small)
    (had.2.2.2.2.2.2.2.2.1.trans C.amplitude_small)
    (had.2.2.2.2.2.2.2.2.2.2.trans C.parameterSlack_small) ht hz

theorem mixedDampedMiddleArguments_layout {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ) (x : Space a) (hL : (C.layout x).1 ≠ 0) :
    (mixedEquiv S.left.count S.right.count S.ordinaryDimension) (mixedDampedMiddleArguments C A x) =
      mixedFiniteMiddleParameters S (C.layout x)
        (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1)
        (K.solution x (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1)) := by
  rw [mixedDampedMiddleArguments,ContinuousLinearEquiv.apply_symm_apply]
  dsimp only [mixedFiniteMiddleParameters,mixedReciprocalMiddleLength,mixedReciprocalMiddleDamping]
  rw [mixedProfiles_eq_finite S.left _ _ _ _ hL,mixedProfiles_eq_finite S.right _ _ _ _ hL]

/-- The transformed ORIGINAL trajectory solves the exact independent
middle generator. Only the original derivative and affine time change
are used. Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_damped_middle_original_derivative {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ) (hA : 0 ≤ A) (x : Space a) (hx : x ∈ K.domain)
    (hcut : mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1 ≤ 1/2)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => K.solution x
      (layerMiddleTime (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) u)-S.stateCenter)
      (mixedFiniteField S ((mixedEquiv _ _ _) (mixedDampedMiddleArguments C A x),t,
        K.solution x (layerMiddleTime (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) t)-S.stateCenter)) t := by
  let δ := mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1
  have had := (C.admitted x).mp hx
  have hδ : δ ∈ Icc (0 : ℝ) (1/2) :=
    ⟨(mixedReciprocalCut_bounds A _ _ hA had.1 had.2.1).1,hcut⟩
  have hd := (mixedFiniteField_original_derivative C x hx _ (layerMiddleTime_mem hδ ht)).comp t
    (layerMiddleTime_derivative δ t)
  rw [mixedDampedMiddleArguments_layout C A x had.1.ne',mixedFiniteMiddle_field]
  convert hd using 1 <;> dsimp only [Function.comp_def,δ] <;> ring

/-- The old middle path stays in the BROAD original analytic domain.
Its state is not required to stay inside the new input-state radius.
Source: 10-terminal.tex:973–1029. -/
theorem mixed_damped_middle_original_domain {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ) (hA : 0 ≤ A) (x : Space a) (hx : x ∈ K.domain)
    (hcut : mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1 ≤ 1/2)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((mixedEquiv _ _ _) (mixedDampedMiddleArguments C A x),t,
      K.solution x (layerMiddleTime (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) t)-S.stateCenter) ∈
        mixedFiniteDomain S := by
  have had := (C.admitted x).mp hx
  have hδ := (mixedReciprocalCut_bounds A _ _ hA had.1 had.2.1).1
  have htime := layerMiddleTime_mem ⟨hδ,hcut⟩ ht
  rw [mixedDampedMiddleArguments_layout C A x had.1.ne']
  change complexify (mixedFiniteArgument S _) ∈ S.field.domain
  rw [mixedFiniteMiddle_argument]
  exact mixedFiniteField_original_domain C x hx _ _ htime (C.trajectory_room x hx _ htime)

end Hilbert16.RawPackets
