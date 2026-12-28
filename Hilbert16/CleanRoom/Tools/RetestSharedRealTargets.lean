import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.CastValue
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestFormalZeroUniqueness
import Hilbert16.Retest.PrefixSupport
/-! # Real target transport between packet frames with common physical values -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical Hilbert16.Retest

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketCore Tag' F n b} {R : PacketRequest m n k b}

/-- The selected target scale is its actual real packet scale, even
when its complex determination data were independently selected. -/
theorem PacketTargets.flag_scale_real (T : PacketTargets C R) (q : ℕ) (i : Fin m) :
    T.flag.scale q i = C.realScaleFunction (T.point q) i := by
  have band : T.firstBand = C.firstBand := Fin.ext (T.firstBand_zero.trans C.firstBand_zero.symm)
  have same := RepresentativeAt.value_eq_of_eq
    ((T.logarithm q i).cast (congrArg (fun j => C.logarithm true j i) band))
    (C.realLogarithm _ (T.point_admissible q) i) (T.lift_real q) rfl
  rw [RepresentativeAt.cast_value] at same
  exact (T.flag_scale q i).trans ((congrArg (fun z : ℂ => Real.exp z.re) same).trans
    (C.realScale_identity _ (T.point_admissible q) i).symm)

/-- The target's background value is its actual original real
background value on the selected point. -/
theorem PacketTargets.flag_background_real (T : PacketTargets C R) (q : ℕ) (i : Fin m) :
    T.flag.background q i = C.realBackgroundFunction (T.point q) i := by
  have band : T.firstBand = C.firstBand := Fin.ext (T.firstBand_zero.trans C.firstBand_zero.symm)
  have same := RepresentativeAt.value_eq_of_eq
    ((T.background q i).cast (congrArg (fun j => C.background true j i) band))
    (C.realBackground _ (T.point_admissible q) i) (T.lift_real q) rfl
  rw [RepresentativeAt.cast_value] at same
  rw [T.flag_background,same,C.realBackground_identity]
  rfl

/-- Common real scale and background reads transfer a saturated flag
sequence to the other packet's own actual local real representatives.
No common complex evaluation or common lateral lifts are needed. -/
def PacketTargets.transferReal (T : PacketTargets C R)
    (room : ∀ q, T.point q ∈ Q.realDomain)
    (scale : ∀ q, Q.realScaleFunction (T.point q) = C.realScaleFunction (T.point q))
    (background : ∀ q, Q.realBackgroundFunction (T.point q) = C.realBackgroundFunction (T.point q)) :
    PacketTargets Q R where
  firstBand := Q.firstBand
  firstBand_zero := Q.firstBand_zero
  point := T.point
  point_admissible := room
  lift := fun q => Q.realLift (T.point q)
  lift_real := fun _ => rfl
  central := fun q => Q.realCentral _ (room q)
  logarithm := fun q i => Q.realLogarithm _ (room q) i
  background := fun q i => Q.realBackground _ (room q) i
  logarithm_real := fun q i => Q.real_logarithm_values _ (room q) i
  background_real := fun q i => Q.real_background_values _ (room q) i
  ordinary_range := T.ordinary_range
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale := fun q i => by
    rw [T.flag_scale_real q i,← scale q,Q.realScale_identity _ (room q) i]
  flag_background := fun q i => by
    rw [T.flag_background_real q i,← background q,Q.realBackground_identity _ (room q) i]
    rfl

/-- Along its actual real targets the selected complex logarithm
yields the positive real scale as a complex number. -/
theorem PacketTargets.exp_logarithm_eq_scale (T : PacketTargets C R) (q : ℕ) (i : Fin m) :
    Complex.exp (T.logarithm q i).value = (T.flag.scale q i : ℂ) := by
  have real : (T.logarithm q i).value = ((T.logarithm q i).value.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [T.logarithm_real q i]
  rw [real,← Complex.ofReal_exp,T.flag_scale]

/-- Real target normalized values depend solely on the physical scales
and real values. -/
theorem PacketTargets.normalizedValue_real (T : PacketTargets C R) (ν : FlagExponent m) (q : ℕ) :
    T.normalizedValue ν q = Complex.exp (∑ j, (exponentCoordinates m ν j : ℂ) * (T.flag.scale q j : ℂ)) *
      C.realFunction (T.point q) := by
  unfold PacketTargets.normalizedValue PacketTargets.actualValue
  simp only [T.exp_logarithm_eq_scale]
  rw [RepresentativeAt.value_eq_of_eq (T.central q) (C.realCentral _ (T.point_admissible q)) (T.lift_real q) rfl,
    C.realFunction_identity]

theorem PacketTargets.transferReal_normalizedValue (T : PacketTargets C R)
    (room : ∀ q, T.point q ∈ Q.realDomain)
    (scale : ∀ q, Q.realScaleFunction (T.point q) = C.realScaleFunction (T.point q))
    (background : ∀ q, Q.realBackgroundFunction (T.point q) = C.realBackgroundFunction (T.point q))
    (same : ∀ q, Q.realFunction (T.point q) = C.realFunction (T.point q)) (ν : FlagExponent m) (q : ℕ) :
    (T.transferReal room scale background).normalizedValue ν q = T.normalizedValue ν q := by
  rw [PacketTargets.normalizedValue_real,PacketTargets.normalizedValue_real]
  change _ * Q.realFunction (T.point q) = _
  rw [same q]
  rfl

#print axioms PacketTargets.transferReal
#print axioms PacketTargets.transferReal_normalizedValue

end Hilbert16.Blueprint
