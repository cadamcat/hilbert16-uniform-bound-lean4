import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.TerminalAnnuli.LayerField
/-! # Original trajectories on the exact reanchored middle layer interval -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

def layerMiddleOriginalParameters {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (x : Space a) : LayerMiddleParameters S :=
  (((C.layout x).1 - 2 * A,
    layerProfiles S.left A 1 (C.layout x).2.1,
    layerProfiles S.right A 1 (C.layout x).2.2.1,
    K.solution x (A / (C.layout x).1), (C.layout x).2.2.2.2), A / (C.layout x).1)

def layerMiddleOriginalTrajectory {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (x : Space a) (s : ℝ) : ℝ :=
  K.solution x (layerMiddleTime (A / (C.layout x).1) s) - S.base.stateCenter

theorem layerMiddleArguments_original {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (x : Space a) (hq : (C.layout x).1 ≠ 0) (s z : ℝ) :
    layerMiddleBaseArgument S (layerMiddleOriginalParameters C A x, s, z - S.base.stateCenter) =
      Fin.append (Fin.append (fun _ : Fin 1 => layerMiddleTime (A / (C.layout x).1) s)
        (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2 ∧
    layerMiddleArgument S (layerMiddleOriginalParameters C A x, s, z - S.base.stateCenter) =
      Fin.append (Fin.append (Fin.append (Fin.append
        (fun _ : Fin 1 => layerMiddleTime (A / (C.layout x).1) s)
        (layerProfiles S.left (C.layout x).1 (layerMiddleTime (A / (C.layout x).1) s) (C.layout x).2.1))
        (layerProfiles S.right (C.layout x).1 (1 - layerMiddleTime (A / (C.layout x).1) s) (C.layout x).2.2.1))
        (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2 := by
  constructor
  · simp only [layerMiddleBaseArgument, layerMiddleOriginalParameters, sub_add_cancel]
  · have he := layerProfiles_middle_reanchor S.left A (C.layout x).1 s (C.layout x).2.1 hq
    have hd := layerProfiles_middle_reanchor S.right A (C.layout x).1 (1 - s) (C.layout x).2.2.1 hq
    rw [← layerMiddleTime_complement] at hd
    simpa only [layerMiddleArgument, layerMiddleOriginalParameters, sub_add_cancel] using
      congrArg₂ (fun E H => Fin.append (Fin.append (Fin.append (Fin.append
        (fun _ : Fin 1 => layerMiddleTime (A / (C.layout x).1) s) E) H)
        (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2) he.symm hd.symm

theorem layerMiddleTime_original_mem {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (hA : 0 ≤ A)
    (x : Space a) (hx : x ∈ K.domain) (hAq : 2 * A ≤ (C.layout x).1)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    layerMiddleTime (A / (C.layout x).1) s ∈ Icc (0 : ℝ) 1 :=
  layerMiddleTime_mem
    (layerMiddleShift_mem hA (C.threshold_positive.trans ((C.admitted x).mp hx).1) hAq) hs

/-- The original middle trajectory solves the same independent shifted
field on every admitted old argument with the stated clock inequality.
The coefficient of the fast term is exactly the residual clock.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem layerMiddle_original_derivative {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (hA : 0 ≤ A)
    (x : Space a) (hx : x ∈ K.domain) (hAq : 2 * A ≤ (C.layout x).1)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (layerMiddleOriginalTrajectory C A x)
      (layerMiddleField S (layerMiddleOriginalParameters C A x, s, layerMiddleOriginalTrajectory C A x s)) s := by
  have hq := C.threshold_positive.trans ((C.admitted x).mp hx).1
  have ht := layerMiddleTime_original_mem C A hA x hx hAq s hs
  have hd := ((K.solution_derivative x hx _ ht).comp s
    (layerMiddleTime_derivative (A / (C.layout x).1) s)).sub_const S.base.stateCenter
  have hf := C.field_identity x _ _ (K.solution_room x hx _ ht) hx
  obtain ⟨hb, hl⟩ := layerMiddleArguments_original C A x hq.ne' s
    (K.solution x (layerMiddleTime (A / (C.layout x).1) s))
  have heq : K.field (x, layerMiddleTime (A / (C.layout x).1) s,
      K.solution x (layerMiddleTime (A / (C.layout x).1) s)) * (1 - 2 * (A / (C.layout x).1)) =
      layerMiddleField S (layerMiddleOriginalParameters C A x, s, layerMiddleOriginalTrajectory C A x s) := by
    dsimp only at hf
    rw [hf, layerMiddleField]
    dsimp only [layerMiddleOriginalTrajectory]
    rw [hb, hl]
    change (_ + (C.layout x).1 * _) * (1 - 2 * (A / (C.layout x).1)) =
      (1 - 2 * (A / (C.layout x).1)) * _ + ((C.layout x).1 - 2 * A) * _
    have scalar (q b f : ℝ) (hne : q ≠ 0) :
        (b + q * f) * (1 - 2 * (A / q)) = (1 - 2 * (A / q)) * b + (q - 2 * A) * f := by
      have hclock : q * (1 - 2 * (A / q)) = q - 2 * A := by field_simp <;> ring
      calc
        (b + q * f) * (1 - 2 * (A / q)) =
          (1 - 2 * (A / q)) * b + (q * (1 - 2 * (A / q))) * f := by ring
        _ = (1 - 2 * (A / q)) * b + (q - 2 * A) * f := by rw [hclock]
    exact scalar _ _ _ hq.ne'
  rw [heq] at hd
  simpa only [layerMiddleOriginalTrajectory, Function.comp_def] using! hd

theorem layerMiddle_original_domain_mem {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (hA : 0 ≤ A)
    (x : Space a) (hx : x ∈ K.domain) (hAq : 2 * A ≤ (C.layout x).1)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (layerMiddleOriginalParameters C A x, s, layerMiddleOriginalTrajectory C A x s) ∈
      layerMiddleDomain S := by
  have h := (C.admitted x).mp hx
  apply layerMiddleDomain_mem S _ _ _ _ (sub_nonneg.mpr hAq)
    (layerMiddleShift_mem hA (C.threshold_positive.trans h.1) hAq) hs
  · exact ((layerProfiles_norm_le _ _ _ _ hA zero_le_one).trans_lt h.2.1).trans C.amplitude_small
  · exact ((layerProfiles_norm_le _ _ _ _ hA zero_le_one).trans_lt h.2.2.1).trans C.amplitude_small
  · exact C.trajectory_room x hx _ (layerMiddleTime_original_mem C A hA x hx hAq s hs)
  · exact h.2.2.2.2.trans C.parameterSlack_small

theorem layerMiddleOriginal_endpoints {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (x : Space a) :
    layerMiddleOriginalTrajectory C A x 0 = K.solution x (A / (C.layout x).1) - S.base.stateCenter ∧
      layerMiddleOriginalTrajectory C A x 1 = K.solution x (1 - A / (C.layout x).1) - S.base.stateCenter := by
  simp only [layerMiddleOriginalTrajectory, (layerMiddleTime_endpoints _).1,
    (layerMiddleTime_endpoints _).2, and_self]

end Hilbert16.RawPackets
