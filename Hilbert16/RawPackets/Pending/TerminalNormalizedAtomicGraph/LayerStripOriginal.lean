import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
/-! # Exact original trajectories on fixed layer endpoint strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem layerProfiles_scaled_time (E : ChargeList) (A q s : ℝ) (e : Space E.count)
    (hq : q ≠ 0) :
    layerProfiles E q (A * q⁻¹ * s) e = layerProfiles E A s e := by
  ext j
  unfold layerProfiles
  congr 2
  field_simp

theorem layerProfiles_strip_reanchor (E : ChargeList) (A q s : ℝ) (e : Space E.count)
    (hq : q ≠ 0) :
    layerProfiles E q (1 - A * q⁻¹ * s) e =
      layerProfiles E A (1 - s) (layerProfiles E (q - A) 1 e) := by
  ext j
  simp only [layerProfiles, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  <;> ring

/-- Reanchored endpoint amplitudes and input state remain independent
arguments of the ordinary strip flow. -/
def layerStripParameters {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (left : Bool) (x : Space a) (v : ℝ) :
    LayerFiniteParameters S :=
  ((C.layout x).1⁻¹,
    if left then (C.layout x).2.1 else layerProfiles S.left ((C.layout x).1 - A) 1 (C.layout x).2.1,
    if left then layerProfiles S.right ((C.layout x).1 - A) 1 (C.layout x).2.2.1 else (C.layout x).2.2.1,
    v, (C.layout x).2.2.2.2)

def layerStripOriginalParameters {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (left : Bool) (x : Space a) : LayerFiniteParameters S :=
  layerStripParameters C A left x (K.solution x (layerStripTime A left (C.layout x).1⁻¹ 0))

theorem layerStripTime_original_mem {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (left : Bool) (hA : 0 < A)
    (x : Space a) (hx : x ∈ K.domain) (hAq : A ≤ (C.layout x).1)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    layerStripTime A left (C.layout x).1⁻¹ s ∈ Icc (0 : ℝ) 1 := by
  have hq := C.threshold_positive.trans ((C.admitted x).mp hx).1
  apply layerStripTime_mem A left hA ⟨inv_nonneg.mpr hq.le, ?_⟩ hs
  simpa only [one_div] using! one_div_le_one_div_of_le hA hAq

theorem layerStripTime_derivative (A : ℝ) (left : Bool) (δ s : ℝ) :
    HasDerivAt (layerStripTime A left δ) (A * δ) s := by
  cases left
  · have heq : layerStripTime A false δ = fun s => A * δ * s + (1 - A * δ) := by
      funext s
      simp only [layerStripTime, Bool.false_eq_true, ite_false]
      ring
    rw [heq]
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id s).const_mul (A * δ)).add_const (1 - A * δ)
  · simpa [layerStripTime] using!
      (hasDerivAt_id s).const_mul (A * δ)

theorem layerStripArguments_original {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (left : Bool) (x : Space a) (hq : (C.layout x).1 ≠ 0)
    (s z : ℝ) :
    layerStripBaseArgument S A left (layerStripOriginalParameters C A left x, s, z - S.base.stateCenter) =
      Fin.append (Fin.append (fun _ : Fin 1 => layerStripTime A left (C.layout x).1⁻¹ s)
        (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2 ∧
    layerStripArgument S A left (layerStripOriginalParameters C A left x, s, z - S.base.stateCenter) =
      Fin.append (Fin.append (Fin.append (Fin.append
        (fun _ : Fin 1 => layerStripTime A left (C.layout x).1⁻¹ s)
        (layerProfiles S.left (C.layout x).1 (layerStripTime A left (C.layout x).1⁻¹ s) (C.layout x).2.1))
        (layerProfiles S.right (C.layout x).1 (1 - layerStripTime A left (C.layout x).1⁻¹ s) (C.layout x).2.2.1))
        (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2 := by
  constructor
  · simp only [layerStripBaseArgument, layerStripOriginalParameters, layerStripParameters, sub_add_cancel]
  · cases left
    · have hleft := layerProfiles_strip_reanchor S.left A (C.layout x).1 (1 - s) (C.layout x).2.1 hq
      have hright := layerProfiles_scaled_time S.right A (C.layout x).1 (1 - s) (C.layout x).2.2.1 hq
      simpa only [layerStripArgument, layerStripOriginalParameters, layerStripParameters,
        layerStripTime, Bool.false_eq_true, ite_false, sub_add_cancel, sub_sub_cancel] using
        congrArg₂ (fun E H => Fin.append (Fin.append (Fin.append (Fin.append
          (fun _ : Fin 1 => 1 - A * (C.layout x).1⁻¹ * (1 - s)) E) H)
          (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2) hleft.symm hright.symm
    · have hleft := layerProfiles_scaled_time S.left A (C.layout x).1 s (C.layout x).2.1 hq
      have hright := layerProfiles_strip_reanchor S.right A (C.layout x).1 s (C.layout x).2.2.1 hq
      simpa only [layerStripArgument, layerStripOriginalParameters, layerStripParameters,
        layerStripTime, ite_true, sub_add_cancel] using
        congrArg₂ (fun E H => Fin.append (Fin.append (Fin.append (Fin.append
          (fun _ : Fin 1 => A * (C.layout x).1⁻¹ * s) E) H)
          (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2) hleft.symm hright.symm

/-- Restrict the actual original trajectory to either fixed endpoint strip.
Both profile identities are exact before using the ordinary ODE extension.
Source: 10-terminal.tex:890–945,973–1029; 07-regular.tex:68–81. -/
theorem layerStrip_original_derivative {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (left : Bool) (hA : 0 < A)
    (x : Space a) (hx : x ∈ K.domain) (hAq : A ≤ (C.layout x).1)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => K.solution x (layerStripTime A left (C.layout x).1⁻¹ t) - S.base.stateCenter)
      (layerStripField S A left (layerStripOriginalParameters C A left x, s,
        K.solution x (layerStripTime A left (C.layout x).1⁻¹ s) - S.base.stateCenter)) s := by
  have hq := C.threshold_positive.trans ((C.admitted x).mp hx).1
  have ht := layerStripTime_original_mem C A left hA x hx hAq s hs
  have hd := ((K.solution_derivative x hx _ ht).comp s
    (layerStripTime_derivative A left (C.layout x).1⁻¹ s)).sub_const S.base.stateCenter
  have hf := C.field_identity x _ _ (K.solution_room x hx _ ht) hx
  obtain ⟨hb, hl⟩ := layerStripArguments_original C A left x hq.ne' s
    (K.solution x (layerStripTime A left (C.layout x).1⁻¹ s))
  have heq : K.field (x, layerStripTime A left (C.layout x).1⁻¹ s,
      K.solution x (layerStripTime A left (C.layout x).1⁻¹ s)) * (A * (C.layout x).1⁻¹) =
      layerStripField S A left (layerStripOriginalParameters C A left x, s,
        K.solution x (layerStripTime A left (C.layout x).1⁻¹ s) - S.base.stateCenter) := by
    dsimp only at hf
    rw [hf, layerStripField, hb, hl]
    change (_ + (C.layout x).1 * _) * (A * (C.layout x).1⁻¹) =
      A * (C.layout x).1⁻¹ * _ + A * _
    have scalar (q b f : ℝ) (hne : q ≠ 0) :
        (b + q * f) * (A * q⁻¹) = A * q⁻¹ * b + A * f := by
      calc
        (b + q * f) * (A * q⁻¹) = A * q⁻¹ * b + A * f * (q * q⁻¹) := by ring
        _ = A * q⁻¹ * b + A * f := by rw [mul_inv_cancel₀ hne, mul_one]
    exact scalar _ _ _ hq.ne'
  rw [heq] at hd
  simpa only [Function.comp_def] using hd

end Hilbert16.RawPackets
