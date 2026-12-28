import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
/-! # Actual original mixed kernel arguments for both endpoint intervals -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedEndpointArguments (δ : ℝ) (left : Bool) (x : Space a) (v : ℝ) : Space a :=
  C.layout.symm (mixedFiniteEndpointParameters S (C.layout x) δ left v)

theorem mixedEndpointArguments_layout (δ : ℝ) (left : Bool) (x : Space a) (v : ℝ) :
    C.layout (mixedEndpointArguments C δ left x v) =
      mixedFiniteEndpointParameters S (C.layout x) δ left v := C.layout.apply_symm_apply _

def mixedDampedEndpointArguments (A : ℝ) (left : Bool) (x : Space a) : Space a :=
  mixedEndpointArguments C (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) left x
    (K.solution x (mixedEndpointTime (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) left 0))

theorem mixedDampedEndpointArguments_clocks (A : ℝ) (left : Bool) (x : Space a)
    (hL : (C.layout x).1 ≠ 0) (hW : (C.layout x).2.1 ≠ 0) :
    (C.layout (mixedDampedEndpointArguments C A left x)).1 =
      mixedReciprocalEndpointLength A (C.layout x).1 (C.layout x).2.1 ∧
    (C.layout (mixedDampedEndpointArguments C A left x)).2.1 =
      mixedReciprocalEndpointDamping A (C.layout x).1 (C.layout x).2.1 := by
  rw [mixedDampedEndpointArguments,mixedEndpointArguments_layout]
  exact mixedReciprocalCut_clock_identities A _ _ hL hW

/-- Positive time restriction preserves the original clock ratio and
all independent rate bounds. The shifted endpoint profiles contract
inside the original admitted amplitude box; only the new input state's
original input-radius bound is required.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixedEndpointArguments_admitted (δ : ℝ) (left : Bool) (x : Space a)
    (hx : x ∈ K.domain) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (v : ℝ)
    (hv : |v-S.stateCenter| < C.inputRadius) :
    mixedEndpointArguments C δ left x v ∈ K.domain := by
  obtain ⟨hL,hW,hslope,hleft,hright,hfastL,hfastR,he,hd,_,hη⟩ := (C.admitted x).mp hx
  have hb := mixedFiniteParameterBox_original_mem C x hx (C.layout x).1 (C.layout x).2.1 le_rfl le_rfl
  have hshiftL : 0 ≤ (if left then (0 : ℝ) else 1-δ) := by
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith
  have hshiftR : 0 ≤ (if left then 1-δ else (0 : ℝ)) := by
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith
  have he' := (mixedFiniteProfiles_norm_le S.left _ _ _ _ hb.2.1 hshiftL).trans_lt he
  have hd' := (mixedFiniteProfiles_norm_le S.right _ _ _ _ hb.2.2 hshiftR).trans_lt hd
  let U : MixedFiniteParameters S → Prop := fun p =>
    0 < p.1 ∧ 0 < p.2.1 ∧ (S.damped = false → p.2.1/p.1 < C.maxSlope) ∧
      (∀ j, 0 < S.left.rate (p.2.1/p.1) j) ∧ (∀ j, 0 < S.right.rate (p.2.1/p.1) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower/2 < S.left.rate (p.2.1/p.1) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower/2 < S.right.rate (p.2.1/p.1) j) ∧
      ‖p.2.2.1‖ < C.amplitude ∧ ‖p.2.2.2.1‖ < C.amplitude ∧
      |p.2.2.2.2.1-S.stateCenter| < C.inputRadius ∧ ‖p.2.2.2.2.2-S.parameterCenter‖ < C.parameterSlack
  apply (C.admitted _).mpr
  change U (C.layout (mixedEndpointArguments C δ left x v))
  rw [mixedEndpointArguments_layout]
  dsimp only [U,mixedFiniteEndpointParameters]
  rw [mul_div_mul_right _ _ hδ.ne']
  exact ⟨mul_pos hL hδ,mul_pos hW hδ,hslope,hleft,hright,hfastL,hfastR,he',hd',hv,hη⟩

theorem mixedEndpointArguments_initial (δ : ℝ) (left : Bool) (x : Space a) (v : ℝ)
    (hnew : mixedEndpointArguments C δ left x v ∈ K.domain) :
    K.solution (mixedEndpointArguments C δ left x v) 0 = v := by
  rw [K.solution_initial _ hnew,C.input_identity _ hnew]
  change (C.layout (mixedEndpointArguments C δ left x v)).2.2.2.2.1 = v
  rw [mixedEndpointArguments_layout]
  rfl

end Hilbert16.RawPackets
