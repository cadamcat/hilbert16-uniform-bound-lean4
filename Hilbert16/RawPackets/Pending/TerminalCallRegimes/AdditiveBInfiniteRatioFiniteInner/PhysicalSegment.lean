import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.PowerAdmitCert
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OriginalTube
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoringProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Original additive flows on physical subintervals

The normalized segment is a restriction of the original trajectory.
The canonical reanchored endpoint and the original endpoint agree exactly.
Source: 06-additive.tex:62–86; 10-terminal.tex:890–945;
11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def reanchoredPhysicalPoint (x : Space a) (s h t : ℝ) : ℝ :=
  additiveBActionPoint C x s + t * (additiveBActionPoint C x (s + h) - additiveBActionPoint C x s)

def reanchoredPhysicalTime (x : Space a) (s h t : ℝ) : ℝ :=
  (reanchoredPhysicalPoint C x s h t - (C.layout x).1) /
    (C.outerEndpoint x - (C.layout x).1)

def reanchoredPhysicalState (x : Space a) (s h t : ℝ) : ℝ :=
  K.solution x (reanchoredPhysicalTime C x s h t)

theorem reanchoredPhysicalState_zero (x : Space a) (s h : ℝ) :
    reanchoredPhysicalState C x s h 0 = additiveBActionState C x s := by
  simp only [reanchoredPhysicalState, reanchoredPhysicalTime, reanchoredPhysicalPoint,
    zero_mul, add_zero, additiveBActionState]

theorem reanchoredPhysicalState_one (x : Space a) (s h : ℝ) :
    reanchoredPhysicalState C x s h 1 = additiveBActionState C x (s + h) := by
  simp only [reanchoredPhysicalState, reanchoredPhysicalTime, reanchoredPhysicalPoint,
    one_mul, add_sub_cancel, additiveBActionState]

theorem reanchored_physical_point_mem {x : Space a} (hx : x ∈ K.domain)
    {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : t ∈ Icc (0 : ℝ) 1) :
    reanchoredPhysicalPoint C x s h t ∈
      Icc (additiveBActionPoint C x s) (additiveBActionPoint C x (s + h)) := by
  have hd : 0 ≤ additiveBActionPoint C x (s + h) - additiveBActionPoint C x s :=
    sub_nonneg.mpr (original_action_point_mono C hx hs (by linarith only [hh]))
  have h₀ := mul_nonneg ht.1 hd
  have h₁ := mul_le_mul_of_nonneg_right ht.2 hd
  change additiveBActionPoint C x s ≤ additiveBActionPoint C x s +
    t * (additiveBActionPoint C x (s + h) - additiveBActionPoint C x s) ∧
    additiveBActionPoint C x s + t * (additiveBActionPoint C x (s + h) - additiveBActionPoint C x s) ≤
      additiveBActionPoint C x (s + h)
  constructor <;> linarith only [h₀, h₁]

theorem reanchored_physical_time_mem {x : Space a} (hx : x ∈ K.domain)
    {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x) (ht : t ∈ Icc (0 : ℝ) 1) :
    reanchoredPhysicalTime C x s h t ∈ Icc (0 : ℝ) 1 := by
  have hv := action_point_mem C hx (show s ∈ Icc (0 : ℝ) (additiveBActionLength C x) from
    ⟨hs, by linarith only [hh, hend]⟩)
  have hw := action_point_mem C hx (show s + h ∈ Icc (0 : ℝ) (additiveBActionLength C x) from
    ⟨add_nonneg hs hh, hend⟩)
  have hp := reanchored_physical_point_mem C hx hs hh ht
  have hd := sub_pos.mpr (C.endpoint x hx).1
  exact ⟨div_nonneg (sub_nonneg.mpr (hv.1.trans hp.1)) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right (hp.2.trans hw.2) _)⟩

/-- The canonical inverse computes the very same final physical point,
even before imposing admission in a new independent numerical room. -/
theorem reanchored_canonical_endpoint {x : Space a} (hx : x ∈ K.domain)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    certOuterEndpoint S.slow.count S.left.count S.right.count S.ordinaryDimension
      (reanchoredPoint C x s h) = additiveBActionPoint C x (s + h) := by
  let L := additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension
  change (L (reanchoredPoint C x s h)).1 * boundedActionTime
    ((L (reanchoredPoint C x s h)).2.2.1,
      ((L (reanchoredPoint C x s h)).2.1 - (L (reanchoredPoint C x s h)).1) /
        (L (reanchoredPoint C x s h)).1) 1 = _
  have hl := reanchoredPoint_layout C x s h
  change L (reanchoredPoint C x s h) = _ at hl
  rw [hl]
  rcases ho : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [reanchoredLayout, ho, add_sub_cancel_left]
  have hq := (additiveB_admitted_action_ratio C hx).1
  have hv := action_point_positive C hx hs
  have hδ : δ * q / additiveBActionPoint C x s = δ / (additiveBActionPoint C x s / q) := by
    simp only [ho] at hq
    field_simp
  rw [hδ]
  have hf := action_point_fraction C hx hs hh zero_le_one
  simp only [ho, mul_one] at hf
  exact hf.symm

/-- Restricting the original physical trajectory gives exactly its
physical segment equation, with the original full signed profiles. -/
theorem reanchored_physical_derivative {x : Space a} (hx : x ∈ K.domain)
    {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x) (ht : t ∈ Icc (0 : ℝ) 1) :
    let (q, Q, δ, χ, e, d, _, η) := C.layout x
    let w := reanchoredPhysicalPoint C x s h t
    HasDerivAt (reanchoredPhysicalState C x s h)
      ((additiveBActionPoint C x (s + h) - additiveBActionPoint C x s) *
        S.field.realValue (Fin.append (Fin.append (Fin.append
          (Fin.append (slowProfiles S.slow q Q w χ)
            (additiveLeftProfiles S.left S.leftPower q δ w e))
              (additiveRightProfiles S.right S.rightPower q Q δ w d))
                (fun _ : Fin 1 => reanchoredPhysicalState C x s h t)) η)) t := by
  have htime := reanchored_physical_time_mem C hx hs hh hend ht
  have hd : C.outerEndpoint x - (C.layout x).1 ≠ 0 := (sub_pos.mpr (C.endpoint x hx).1).ne'
  have hder : HasDerivAt (reanchoredPhysicalTime C x s h)
      ((additiveBActionPoint C x (s + h) - additiveBActionPoint C x s) /
        (C.outerEndpoint x - (C.layout x).1)) t := by
    convert
      (((hasDerivAt_const t (additiveBActionPoint C x s)).add
        ((hasDerivAt_id t).mul_const (additiveBActionPoint C x (s + h) - additiveBActionPoint C x s))).sub_const
          (C.layout x).1).div_const (C.outerEndpoint x - (C.layout x).1) using 1 <;>
        first | rfl | ring
  have hy := (K.solution_derivative x hx _ htime).comp t hder
  have hf := C.field_identity x _ _ (K.solution_room x hx _ htime) hx
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [hl] at hf ⊢
  have hp : q + reanchoredPhysicalTime C x s h t * (C.outerEndpoint x - q) =
      reanchoredPhysicalPoint C x s h t := by
    simp only [reanchoredPhysicalTime, hl]
    simp only [hl] at hd
    rw [div_mul_cancel₀ _ hd]
    ring
  rw [hp] at hf
  rw [hf] at hy
  simp only [hl] at hy
  convert hy using 1
  · rfl
  · dsimp only [reanchoredPhysicalState]
    simp only [hl] at hd
    field_simp [hd] <;> ring

end Hilbert16.RawPackets.AdditiveBActionNormalization
