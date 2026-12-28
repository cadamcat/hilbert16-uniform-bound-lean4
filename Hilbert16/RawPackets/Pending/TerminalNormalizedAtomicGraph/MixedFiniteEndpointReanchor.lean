import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
/-! # Exact independent mixed endpoint reanchoring -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

def mixedEndpointTime (δ : ℝ) (left : Bool) (t : ℝ) : ℝ :=
  (if left then 0 else 1-δ)+δ*t

theorem mixedEndpointTime_derivative (δ : ℝ) (left : Bool) (t : ℝ) :
    HasDerivAt (mixedEndpointTime δ left) δ t := by
  simpa only [mixedEndpointTime,id_eq,mul_one,zero_add] using!
    (hasDerivAt_const t (if left then (0 : ℝ) else 1-δ)).add ((hasDerivAt_id t).const_mul δ)

theorem mixedEndpointTime_mem (δ : ℝ) (left : Bool) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : mixedEndpointTime δ left t ∈ Icc (0 : ℝ) 1 := by
  have hlow := mul_nonneg hδ.1 ht.1
  have hupp := mul_le_mul_of_nonneg_left ht.2 hδ.1
  cases left <;> simp only [mixedEndpointTime,Bool.false_eq_true,ite_false,ite_true,zero_add] <;>
    constructor <;> linarith [hδ.1,hδ.2]

theorem mixedEndpointTime_endpoints (δ : ℝ) :
    mixedEndpointTime δ true 0 = 0 ∧ mixedEndpointTime δ true 1 = δ ∧
      mixedEndpointTime δ false 0 = 1-δ ∧ mixedEndpointTime δ false 1 = 1 := by
  simp [mixedEndpointTime]

theorem mixedFiniteProfiles_affine_reanchor (R : MixedRateList) (L W b k t : ℝ)
    (e : Space R.count) :
    mixedFiniteProfiles R (L*k) (W*k) t (mixedFiniteProfiles R L W b e) =
      mixedFiniteProfiles R L W (b+k*t) e := by
  ext j
  simp only [mixedFiniteProfiles,mul_assoc,← Real.exp_add]
  congr 2
  ring

def mixedFiniteEndpointParameters (S : MixedSpec) (p : MixedFiniteParameters S)
    (δ : ℝ) (left : Bool) (v : ℝ) : MixedFiniteParameters S :=
  (p.1*δ,p.2.1*δ,
    mixedFiniteProfiles S.left p.1 p.2.1 (if left then 0 else 1-δ) p.2.2.1,
    mixedFiniteProfiles S.right p.1 p.2.1 (if left then 1-δ else 0) p.2.2.2.1,
    v,p.2.2.2.2.2)

/-- Each endpoint has the same independent original field argument
at its affine time, before any clock, input or amplitude is tied.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945. -/
theorem mixedFiniteEndpoint_argument (S : MixedSpec) (p : MixedFiniteParameters S)
    (δ : ℝ) (left : Bool) (v t z : ℝ) :
    mixedFiniteArgument S (mixedFiniteEndpointParameters S p δ left v,t,z) =
      mixedFiniteArgument S (p,mixedEndpointTime δ left t,z) := by
  have hl : (if left then (0 : ℝ) else 1-δ)+δ*t = mixedEndpointTime δ left t := rfl
  have hr : (if left then 1-δ else (0 : ℝ))+δ*(1-t) = 1-mixedEndpointTime δ left t := by
    cases left <;> simp only [mixedEndpointTime,Bool.false_eq_true,ite_false,ite_true] <;> ring
  dsimp only [mixedFiniteArgument,mixedFiniteEndpointParameters]
  rw [mixedFiniteProfiles_affine_reanchor,mixedFiniteProfiles_affine_reanchor,hl,hr]

/-- Both endpoint generators are exactly the same original generator
multiplied by their positive time fraction. No clock quotient occurs in
this field identity. Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixedFiniteEndpoint_field (S : MixedSpec) (p : MixedFiniteParameters S)
    (δ : ℝ) (left : Bool) (v t z : ℝ) :
    mixedFiniteField S (mixedFiniteEndpointParameters S p δ left v,t,z) =
      δ*mixedFiniteField S (p,mixedEndpointTime δ left t,z) := by
  unfold mixedFiniteField
  rw [mixedFiniteEndpoint_argument]
  cases h : S.damped <;>
    simp only [h,ite_true,Bool.false_eq_true,ite_false,zero_add,mixedFiniteEndpointParameters] <;> ring

end Hilbert16.RawPackets
