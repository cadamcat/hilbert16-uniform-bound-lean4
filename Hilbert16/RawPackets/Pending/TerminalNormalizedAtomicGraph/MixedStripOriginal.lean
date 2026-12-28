import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripProfiles
/-! # The original mixed trajectories on finite endpoint strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

def mixedStripParameters {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A : ℝ) (left : Bool)
    (x : Space a) : MixedFiniteParameters S :=
  (A*(N.scale : ℝ), (A/N.clock (C.layout x).1)*(C.layout x).2.1,
    if left then (C.layout x).2.2.1 else
      mixedProfiles S.left (C.layout x).1 (C.layout x).2.1 (1-A/N.clock (C.layout x).1) (C.layout x).2.2.1,
    if left then mixedProfiles S.right (C.layout x).1 (C.layout x).2.1
      (1-A/N.clock (C.layout x).1) (C.layout x).2.2.2.1 else (C.layout x).2.2.2.1,
    K.solution x (layerStripTime A left (N.clock (C.layout x).1)⁻¹ 0), (C.layout x).2.2.2.2.2)

theorem mixedStripTime_original_mem {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A : ℝ) (left : Bool)
    (hA : 0 < A) (x : Space a) (hx : x ∈ K.domain) (hcut : A ≤ N.clock (C.layout x).1)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    layerStripTime A left (N.clock (C.layout x).1)⁻¹ s ∈ Icc (0 : ℝ) 1 := by
  have hq := N.clock_positive ((C.admitted x).mp hx).1
  apply layerStripTime_mem A left hA ⟨inv_nonneg.mpr hq.le, ?_⟩ hs
  simpa only [one_div] using! one_div_le_one_div_of_le hA hcut

/-- The finite field has the actual old endpoint profiles at every state
on the independent strip. This is an identity of the old field itself.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixedStripArgument_original {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A : ℝ) (left : Bool)
    (x : Space a) (hL : (C.layout x).1 ≠ 0) (s z : ℝ) :
    mixedFiniteArgument S (mixedStripParameters C N A left x, s, z-S.stateCenter) =
      Fin.append (Fin.append (Fin.append
        (mixedProfiles S.left (C.layout x).1 (C.layout x).2.1
          (layerStripTime A left (N.clock (C.layout x).1)⁻¹ s) (C.layout x).2.2.1)
        (mixedProfiles S.right (C.layout x).1 (C.layout x).2.1
          (1-layerStripTime A left (N.clock (C.layout x).1)⁻¹ s) (C.layout x).2.2.2.1))
        (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2.2 := by
  cases left
  · have he := (N.strip_profiles S.left A (C.layout x).1 (C.layout x).2.1 (1-s) (C.layout x).2.2.1 hL).2
    have hd := (N.strip_profiles S.right A (C.layout x).1 (C.layout x).2.1 (1-s) (C.layout x).2.2.2.1 hL).1
    simpa only [mixedFiniteArgument, mixedStripParameters, layerStripTime, Bool.false_eq_true,
      ite_false, sub_add_cancel, sub_sub_cancel, div_eq_mul_inv] using
      congrArg₂ (fun E H => Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z))
        (C.layout x).2.2.2.2.2) he.symm hd.symm
  · have he := (N.strip_profiles S.left A (C.layout x).1 (C.layout x).2.1 s (C.layout x).2.2.1 hL).1
    have hd := (N.strip_profiles S.right A (C.layout x).1 (C.layout x).2.1 s (C.layout x).2.2.2.1 hL).2
    simpa only [mixedFiniteArgument, mixedStripParameters, layerStripTime, ite_true,
      sub_add_cancel, div_eq_mul_inv] using
      congrArg₂ (fun E H => Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z))
        (C.layout x).2.2.2.2.2) he.symm hd.symm

/-- Both endpoint strips solve the existing division-free finite mixed
field with clocks A*D and (A/q)*W, retaining the original state center.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixedStrip_original_derivative {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A : ℝ) (left : Bool)
    (hA : 0 < A) (x : Space a) (hx : x ∈ K.domain) (hcut : A ≤ N.clock (C.layout x).1)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => K.solution x (layerStripTime A left (N.clock (C.layout x).1)⁻¹ u)-S.stateCenter)
      (mixedFiniteField S (mixedStripParameters C N A left x, s,
        K.solution x (layerStripTime A left (N.clock (C.layout x).1)⁻¹ s)-S.stateCenter)) s := by
  have hL := ((C.admitted x).mp hx).1
  have ht := mixedStripTime_original_mem C N A left hA x hx hcut s hs
  let t := layerStripTime A left (N.clock (C.layout x).1)⁻¹ s
  have hd := ((K.solution_derivative x hx t ht).comp s
    (layerStripTime_derivative A left (N.clock (C.layout x).1)⁻¹ s)).sub_const S.stateCenter
  have hf := C.field_identity x t (K.solution x t) (K.solution_room x hx t ht) hx
  have harg := mixedStripArgument_original C N A left x hL.ne' s (K.solution x t)
  have hscale := N.strip_length A (C.layout x).1 hL.ne'
  rw [div_eq_mul_inv] at hscale
  have scalar (g : ℝ) :
      ((if S.damped then -(C.layout x).2.1*K.solution x t else 0)+(C.layout x).1*g)*
          (A*(N.clock (C.layout x).1)⁻¹) =
        (if S.damped then -((A*(N.clock (C.layout x).1)⁻¹)*(C.layout x).2.1)*K.solution x t else 0)+
          (A*(N.scale : ℝ))*g := by
    cases h : S.damped <;> simp only [h, Bool.false_eq_true, ite_false, ite_true, zero_add]
    all_goals linear_combination g*hscale
  have hid : K.field (x,t,K.solution x t)*(A*(N.clock (C.layout x).1)⁻¹) =
      mixedFiniteField S (mixedStripParameters C N A left x, s, K.solution x t-S.stateCenter) := by
    rw [mixedFiniteField, harg, hf]
    simpa only [mixedStripParameters, Prod.fst, Prod.snd, sub_add_cancel, div_eq_mul_inv, t] using!
      scalar (S.field.realValue (Fin.append (Fin.append (Fin.append
        (mixedProfiles S.left (C.layout x).1 (C.layout x).2.1 t (C.layout x).2.2.1)
        (mixedProfiles S.right (C.layout x).1 (C.layout x).2.1 (1-t) (C.layout x).2.2.2.1))
        (fun _ : Fin 1 => K.solution x t)) (C.layout x).2.2.2.2.2))
  rw [hid] at hd
  simpa only [Function.comp_def, t] using hd

end Hilbert16.RawPackets
