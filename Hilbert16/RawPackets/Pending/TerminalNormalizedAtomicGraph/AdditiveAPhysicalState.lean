import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.StableRealField
/-! # The original additive state at arbitrary physical points -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAPhysicalTime (x : Space a) (w : ℝ) : ℝ :=
  if S.sign = -1 then (w - (C.layout x).1) / (C.outerEndpoint x - (C.layout x).1)
  else (C.outerEndpoint x - w) / (C.outerEndpoint x - (C.layout x).1)

def additiveAPhysicalState (x : Space a) (w : ℝ) : ℝ :=
  K.solution x (additiveAPhysicalTime C x w)

def additiveAPhysicalForcing (x : Space a) (w : ℝ) : ℝ :=
  S.field.realValue (Fin.append (Fin.append
    (slowProfiles S.slow (C.layout x).1 (C.layout x).2.1 w (C.layout x).2.2.2.1)
    (fun _ : Fin 1 => additiveAPhysicalState C x w)) (C.layout x).2.2.2.2.2)

theorem additiveAPhysicalTime_mem {x : Space a} (hx : x ∈ K.domain) {w : ℝ}
    (hw : w ∈ Icc (C.layout x).1 (C.outerEndpoint x)) :
    additiveAPhysicalTime C x w ∈ Icc (0 : ℝ) 1 := by
  have hd := sub_pos.mpr (C.endpoint x hx).1
  unfold additiveAPhysicalTime
  split_ifs
  · exact ⟨div_nonneg (sub_nonneg.mpr hw.1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right hw.2 _)⟩
  · exact ⟨div_nonneg (sub_nonneg.mpr hw.2) hd.le,
      (div_le_one hd).mpr (sub_le_sub_left hw.1 _)⟩

theorem additiveAPhysicalTime_point {x : Space a} (hx : x ∈ K.domain) (w : ℝ) :
    (if S.sign = -1 then (C.layout x).1 + additiveAPhysicalTime C x w *
        (C.outerEndpoint x - (C.layout x).1)
      else C.outerEndpoint x - additiveAPhysicalTime C x w *
        (C.outerEndpoint x - (C.layout x).1)) = w := by
  have hd : C.outerEndpoint x - (C.layout x).1 ≠ 0 := (sub_pos.mpr (C.endpoint x hx).1).ne'
  unfold additiveAPhysicalTime
  split_ifs <;> rw [div_mul_cancel₀ _ hd] <;> ring

theorem additiveAPhysicalTime_derivative (x : Space a) (w : ℝ) :
    HasDerivAt (additiveAPhysicalTime C x)
      (-S.sign / (C.outerEndpoint x - (C.layout x).1)) w := by
  change HasDerivAt (fun u : ℝ => if S.sign = -1 then
    (u - (C.layout x).1) / (C.outerEndpoint x - (C.layout x).1)
    else (C.outerEndpoint x - u) / (C.outerEndpoint x - (C.layout x).1)) _ w
  rcases S.sign_choice with h | h
  · simpa only [h, ite_true, neg_neg, id_eq] using
      ((hasDerivAt_id w).sub_const (C.layout x).1).div_const
        (C.outerEndpoint x - (C.layout x).1)
  · simpa only [h, show (1 : ℝ) ≠ -1 by norm_num, ite_false, id_eq] using
      ((hasDerivAt_id w).const_sub (C.outerEndpoint x)).div_const
        (C.outerEndpoint x - (C.layout x).1)

/-- The physical state solves the original field at every point of the
actual interval, in either damped orientation. -/
theorem additiveAPhysicalState_derivative {x : Space a} (hx : x ∈ K.domain) {w : ℝ}
    (hw : w ∈ Icc (C.layout x).1 (C.outerEndpoint x)) :
    HasDerivAt (additiveAPhysicalState C x)
      (S.sign * (1 + (C.layout x).2.2.1 * (C.layout x).1 / w) *
        additiveAPhysicalState C x w + additiveAPhysicalForcing C x w / w) w := by
  have ht := additiveAPhysicalTime_mem C hx hw
  have hd := (K.solution_derivative x hx _ ht).comp w (additiveAPhysicalTime_derivative C x w)
  have hf := C.field_identity x _ _ (K.solution_room x hx _ ht) hx
  dsimp only at hf
  rw [additiveAPhysicalTime_point C hx] at hf
  apply hd.congr_deriv
  rw [hf]
  have hspan : C.outerEndpoint x - (C.layout x).1 ≠ 0 := (sub_pos.mpr (C.endpoint x hx).1).ne'
  change (-S.sign * (C.outerEndpoint x - (C.layout x).1) *
      (S.sign * (1 + (C.layout x).2.2.1 * (C.layout x).1 / w) *
        additiveAPhysicalState C x w + additiveAPhysicalForcing C x w / w)) *
      (-S.sign / (C.outerEndpoint x - (C.layout x).1)) = _
  rcases S.sign_choice with h | h <;> rw [h] <;> field_simp [hspan] <;> ring

/-- The full old working profile tube and original trajectory room give
the SAME field's global bound on every physical point. No normalized
small-input assumption is used. Source: 10-terminal.tex:316–330,973–1029. -/
theorem additiveAPhysicalForcing_bound
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) {w : ℝ}
    (hw : w ∈ Icc (C.layout x).1 (C.outerEndpoint x)) :
    |additiveAPhysicalForcing C x w| ≤ S.field.bound := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := working
  have hd : 0 < C.outerEndpoint x - (C.layout x).1 := sub_pos.mpr (C.endpoint x hx).1
  let u := (w - (C.layout x).1) / (C.outerEndpoint x - (C.layout x).1)
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hw.1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right hw.2 _)⟩
  have hpoint : (C.layout x).1 + u * (C.outerEndpoint x - (C.layout x).1) = w := by
    dsimp only [u]
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  have hp := (hb x hx u hu).1
  change ‖slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
    ((C.layout x).1 + u * (C.outerEndpoint x - (C.layout x).1)) (C.layout x).2.2.2.1‖ ≤ ρ at hp
  rw [hpoint] at hp
  have hz := C.trajectory_room x hx _ (additiveAPhysicalTime_mem C hx hw)
  have hη := ((C.admitted x).mp hx).2.2.2.2.2.trans C.parameterSlack_small
  have hmem := S.larger_room
    (complexify (slowProfiles S.slow (C.layout x).1 (C.layout x).2.1 w (C.layout x).2.2.2.1))
    (additiveAPhysicalState C x w : ℂ) (complexify (C.layout x).2.2.2.2.2)
    (by rw [Hilbert16.TerminalAnnuli.norm_complexify]; exact hp.trans_lt hρS)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, additiveAPhysicalState] using hz)
    (by rw [norm_complexify_sub]; exact hη)
  have hmem' : complexify (Fin.append (Fin.append
      (slowProfiles S.slow (C.layout x).1 (C.layout x).2.1 w (C.layout x).2.2.2.1)
      (fun _ : Fin 1 => additiveAPhysicalState C x w)) (C.layout x).2.2.2.2.2) ∈ S.field.domain := by
    have hstate : complexify (fun _ : Fin 1 => additiveAPhysicalState C x w) =
        (fun _ : Fin 1 => (additiveAPhysicalState C x w : ℂ)) := rfl
    simpa only [complexify_append, hstate] using hmem
  exact (Complex.abs_re_le_norm _).trans (S.field.bounded _ hmem')

end Hilbert16.RawPackets
