import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OriginalTube
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Endpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Physical restrictions of the original additive flow

Affine physical interpolation retains the original solution and its full
signed profiles. Its action coordinate remains between the chosen cuts.
Source: 06-additive.tex:146–168; 10-terminal.tex:890–945,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

private theorem original_action_strict {x : Space a} (hx : x ∈ K.domain) :
    StrictMonoOn (action (C.layout x).1 (C.layout x).2.2.1) (Ici (C.layout x).1) := by
  have hm := additiveB_admitted_action_ratio C hx
  apply strictMonoOn_additiveAction _ _ hm.1
  rw [abs_mul, abs_of_pos hm.1]
  nlinarith only [hm.1, hm.2.1]

/-- The positive original action inverse recovers every physical point
above its initial clock. -/
theorem original_physical_as_action {x : Space a} (hx : x ∈ K.domain)
    {v : ℝ} (hv : (C.layout x).1 ≤ v) :
    additiveBActionPoint C x (action (C.layout x).1 (C.layout x).2.2.1 v -
      (C.layout x).1) = v := by
  have hm := additiveB_admitted_action_ratio C hx
  have hmono := original_action_strict C hx
  have hbase : action (C.layout x).1 (C.layout x).2.2.1 (C.layout x).1 =
      (C.layout x).1 := by simp [action, hm.1.ne']
  have hu : 0 ≤ action (C.layout x).1 (C.layout x).2.2.1 v - (C.layout x).1 := by
    have hh := hmono.monotoneOn (mem_Ici.mpr (show (C.layout x).1 ≤ (C.layout x).1 from le_rfl)) hv hv
    rw [hbase] at hh
    exact sub_nonneg.mpr hh
  have hp := additiveB_action_point_spec _ _ _ hm.1 hm.2.1 hu
  apply hmono.injOn hp.1 hv
  simpa only [add_sub_cancel] using hp.2

/-- A physical interval between two action points is contained in the
same closed action interval. -/
theorem physical_action_coordinate_mem {x : Space a} (hx : x ∈ K.domain)
    {s r v : ℝ} (hs : 0 ≤ s) (hr : s ≤ r)
    (hv : v ∈ Icc (additiveBActionPoint C x s) (additiveBActionPoint C x r)) :
    action (C.layout x).1 (C.layout x).2.2.1 v - (C.layout x).1 ∈ Icc s r := by
  have hm := additiveB_admitted_action_ratio C hx
  have hp := additiveB_action_point_spec _ _ s hm.1 hm.2.1 hs
  have hq := additiveB_action_point_spec _ _ r hm.1 hm.2.1 (hs.trans hr)
  change (C.layout x).1 ≤ additiveBActionPoint C x s ∧
    action _ _ (additiveBActionPoint C x s) = (C.layout x).1 + s at hp
  change (C.layout x).1 ≤ additiveBActionPoint C x r ∧
    action _ _ (additiveBActionPoint C x r) = (C.layout x).1 + r at hq
  have hmono := (original_action_strict C hx).monotoneOn
  have h₀ := hmono hp.1 (hp.1.trans hv.1) hv.1
  have h₁ := hmono (hp.1.trans hv.1) hq.1 hv.2
  change action _ _ (additiveBActionPoint C x s) ≤ _ at h₀
  change _ ≤ action _ _ (additiveBActionPoint C x r) at h₁
  rw [hp.2] at h₀
  rw [hq.2] at h₁
  exact ⟨by linarith only [h₀], by linarith only [h₁]⟩

/-- Physical interpolation between two retained original action points. -/
def actionPhysicalPoint (x : Space a) (s r t : ℝ) : ℝ :=
  additiveBActionPoint C x s + t * (additiveBActionPoint C x r - additiveBActionPoint C x s)

/-- The original normalized time at a physical interpolated point. -/
def actionPhysicalTime (x : Space a) (s r t : ℝ) : ℝ :=
  (actionPhysicalPoint C x s r t - (C.layout x).1) /
    (C.outerEndpoint x - (C.layout x).1)

/-- The original trajectory restricted to the physical interval. -/
def actionPhysicalState (x : Space a) (s r t : ℝ) : ℝ :=
  K.solution x (actionPhysicalTime C x s r t)

theorem actionPhysicalState_zero (x : Space a) (s r : ℝ) :
    actionPhysicalState C x s r 0 = additiveBActionState C x s := by
  simp only [actionPhysicalState, actionPhysicalTime, actionPhysicalPoint,
    zero_mul, add_zero, additiveBActionState]

theorem actionPhysicalState_one (x : Space a) (s r : ℝ) :
    actionPhysicalState C x s r 1 = additiveBActionState C x r := by
  simp only [actionPhysicalState, actionPhysicalTime, actionPhysicalPoint,
    one_mul, add_sub_cancel, additiveBActionState]

theorem action_physical_point_mem {x : Space a} (hx : x ∈ K.domain)
    {s r t : ℝ} (hs : 0 ≤ s) (hr : s ≤ r) (ht : t ∈ Icc (0 : ℝ) 1) :
    actionPhysicalPoint C x s r t ∈
      Icc (additiveBActionPoint C x s) (additiveBActionPoint C x r) := by
  have hm := additiveB_admitted_action_ratio C hx
  have hp := additiveB_action_point_spec _ _ s hm.1 hm.2.1 hs
  have hq := additiveB_action_point_spec _ _ r hm.1 hm.2.1 (hs.trans hr)
  have horder : additiveBActionPoint C x s ≤ additiveBActionPoint C x r := by
    apply (original_action_strict C hx).le_iff_le hp.1 hq.1 |>.mp
    rw [hp.2, hq.2]
    linarith only [hr]
  have hd := sub_nonneg.mpr horder
  have h₀ := mul_nonneg ht.1 hd
  have h₁ := mul_le_mul_of_nonneg_right ht.2 hd
  change _ ≤ additiveBActionPoint C x s + t * _ ∧
    additiveBActionPoint C x s + t * _ ≤ _
  constructor <;> linarith only [h₀, h₁]

theorem action_physical_time_mem {x : Space a} (hx : x ∈ K.domain)
    {s r t : ℝ} (hs : 0 ≤ s) (hr : s ≤ r)
    (hend : r ≤ additiveBActionLength C x) (ht : t ∈ Icc (0 : ℝ) 1) :
    actionPhysicalTime C x s r t ∈ Icc (0 : ℝ) 1 := by
  have hv := action_point_mem C hx ⟨hs, hr.trans hend⟩
  have hw := action_point_mem C hx ⟨hs.trans hr, hend⟩
  have hp := action_physical_point_mem C hx hs hr ht
  have hd := sub_pos.mpr (C.endpoint x hx).1
  exact ⟨div_nonneg (sub_nonneg.mpr (hv.1.trans hp.1)) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right (hp.2.trans hw.2) _)⟩

/-- Every state on the physical restriction is an original action state
between the same cuts, uniformly over the whole physical time interval. -/
theorem action_physical_state_as_action {x : Space a} (hx : x ∈ K.domain)
    {s r t : ℝ} (hs : 0 ≤ s) (hr : s ≤ r) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc s r, actionPhysicalState C x s r t = additiveBActionState C x u := by
  have hp := action_physical_point_mem C hx hs hr ht
  have hm := additiveB_admitted_action_ratio C hx
  have hq := (additiveB_action_point_spec _ _ s hm.1 hm.2.1 hs).1
  refine ⟨action (C.layout x).1 (C.layout x).2.2.1 (actionPhysicalPoint C x s r t) -
    (C.layout x).1, physical_action_coordinate_mem C hx hs hr hp, ?_⟩
  unfold additiveBActionState
  rw [original_physical_as_action C hx (hq.trans hp.1)]
  rfl

/-- The physical restriction satisfies the original field equation,
with every original signed profile retained. -/
theorem action_physical_derivative {x : Space a} (hx : x ∈ K.domain)
    {s r t : ℝ} (hs : 0 ≤ s) (hr : s ≤ r)
    (hend : r ≤ additiveBActionLength C x) (ht : t ∈ Icc (0 : ℝ) 1) :
    let (q, Q, δ, χ, e, d, _, η) := C.layout x
    let v := actionPhysicalPoint C x s r t
    HasDerivAt (actionPhysicalState C x s r)
      ((additiveBActionPoint C x r - additiveBActionPoint C x s) *
        S.field.realValue (Fin.append (Fin.append (Fin.append
          (Fin.append (slowProfiles S.slow q Q v χ)
            (additiveLeftProfiles S.left S.leftPower q δ v e))
              (additiveRightProfiles S.right S.rightPower q Q δ v d))
                (fun _ : Fin 1 => actionPhysicalState C x s r t)) η)) t := by
  have htime := action_physical_time_mem C hx hs hr hend ht
  have hd : C.outerEndpoint x - (C.layout x).1 ≠ 0 := (sub_pos.mpr (C.endpoint x hx).1).ne'
  have hder : HasDerivAt (actionPhysicalTime C x s r)
      ((additiveBActionPoint C x r - additiveBActionPoint C x s) /
        (C.outerEndpoint x - (C.layout x).1)) t := by
    convert
      (((hasDerivAt_const t (additiveBActionPoint C x s)).add
        ((hasDerivAt_id t).mul_const (additiveBActionPoint C x r - additiveBActionPoint C x s))).sub_const
          (C.layout x).1).div_const (C.outerEndpoint x - (C.layout x).1) using 1 <;>
        first | rfl | ring
  have hy := (K.solution_derivative x hx _ htime).comp t hder
  have hf := C.field_identity x _ _ (K.solution_room x hx _ htime) hx
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [hl] at hf ⊢
  have hp : q + actionPhysicalTime C x s r t * (C.outerEndpoint x - q) =
      actionPhysicalPoint C x s r t := by
    simp only [actionPhysicalTime, hl]
    simp only [hl] at hd
    rw [div_mul_cancel₀ _ hd]
    ring
  rw [hp] at hf
  rw [hf] at hy
  simp only [hl] at hy
  convert hy using 1
  · rfl
  · dsimp only [actionPhysicalState]
    simp only [hl] at hd
    field_simp [hd] <;> ring

end Hilbert16.RawPackets.AdditiveBActionNormalization
