import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointOriginal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldReal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Independent endpoint controls in the original source room

Signed profiles at both internal endpoints keep the original common
profile margin. Source: 10-terminal.tex:540–555,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def stripSlow (x : Space a) (s h : ℝ) : Space S.slow.count :=
  let (q, Q, _, χ, _, _, _, _) := C.layout x
  fun i => if S.slow.exponent i < 0 then
    slowProfiles S.slow q Q (additiveBActionPoint C x s) χ i
  else slowProfiles S.slow q Q (additiveBActionPoint C x (s + h)) χ i

def stripDelta (x : Space a) (s : ℝ) : ℝ :=
  (C.layout x).2.2.1 / (additiveBActionPoint C x s / (C.layout x).1)

theorem stripDelta_bound {x : Space a} (hx : x ∈ K.domain) {s : ℝ} (hs : 0 ≤ s) :
    |stripDelta C x s| ≤ C.amplitude := by
  have hm := additiveB_admitted_action_ratio C hx
  have hp : (C.layout x).1 ≤ additiveBActionPoint C x s :=
    (additiveB_action_point_spec _ _ s hm.1 hm.2.1 hs).1
  have hrat : 1 ≤ additiveBActionPoint C x s / (C.layout x).1 := (le_div_iff₀ hm.1).mpr (by simpa using hp)
  have hδ : |(C.layout x).2.2.1| < C.amplitude := ((C.admitted x).mp hx).2.2.1
  unfold stripDelta
  rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hrat)]
  exact (div_le_self (abs_nonneg _) hrat).trans hδ.le

theorem stripSlow_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {x : Space a} {s h : ℝ}
    (hs : ‖slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
      (additiveBActionPoint C x s) (C.layout x).2.2.2.1‖ ≤ ρ)
    (he : ‖slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
      (additiveBActionPoint C x (s + h)) (C.layout x).2.2.2.1‖ ≤ ρ) :
    ‖stripSlow C x s h‖ ≤ ρ := by
  apply (pi_norm_le_iff_of_nonneg hρ).mpr
  intro i
  simp only [stripSlow]
  split_ifs
  · exact (norm_le_pi_norm _ i).trans hs
  · exact (norm_le_pi_norm _ i).trans he

theorem endpoint_original_profiles {x : Space a} (hx : x ∈ K.domain)
    {s h t z : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    let q := (C.layout x).1
    let Q := (C.layout x).2.1
    let δ := (C.layout x).2.2.1
    let w := additiveBActionPoint C x (s + h * t)
    let u := endpointArgs S (segmentPoint C x 0 s h) t z
    realSlowProfile S u = slowProfiles S.slow q Q w (C.layout x).2.2.2.1 ∧
    realLeftProfile S u = additiveLeftProfiles S.left S.leftPower q δ w (C.layout x).2.2.2.2.1 ∧
    realRightProfile S u = additiveRightProfiles S.right S.rightPower q Q δ w (C.layout x).2.2.2.2.2.1 := by
  have heq := endpoint_original_source C hx s h t z hs hh ht
  refine ⟨?_, ?_, ?_⟩
  · funext i
    have h := congrFun heq (Fin.castAdd S.ordinaryDimension
      (Fin.castAdd 1 (Fin.castAdd S.right.count (Fin.castAdd S.left.count i))))
    simp only [realSource, Fin.append_left] at h
    exact h
  · funext i
    have h := congrFun heq (Fin.castAdd S.ordinaryDimension
      (Fin.castAdd 1 (Fin.castAdd S.right.count (Fin.natAdd S.slow.count i))))
    simp only [realSource, Fin.append_left, Fin.append_right] at h
    exact h
  · funext i
    have h := congrFun heq (Fin.castAdd S.ordinaryDimension
      (Fin.castAdd 1 (Fin.natAdd (S.slow.count + S.left.count) i)))
    simp only [realSource, Fin.append_left, Fin.append_right] at h
    exact h

end Hilbert16.RawPackets.AdditiveBActionNormalization
