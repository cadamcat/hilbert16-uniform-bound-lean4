import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LocalProfiles
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
/-! # Real restriction of the independent local additive field

The complex profiles restrict to the same signed endpoint powers as the
original real action segment. Source: 10-terminal.tex:521–555,936–945.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable (S : AdditiveBSpec)

def realTimeArgument (x : Args S ℝ) : (ℝ × ℝ) × ℝ :=
  ((control S x 0, control S x 1), time S x)

def realSlowProfile (x : Args S ℝ) : Space S.slow.count := fun i =>
  slow S x i * if S.slow.exponent i < 0 then
    boundedActionTime (realTimeArgument S x).1 (realTimeArgument S x).2 ^ (S.slow.exponent i : ℝ)
  else (boundedActionTime (realTimeArgument S x).1 (realTimeArgument S x).2 /
    boundedActionTime (realTimeArgument S x).1 1) ^ (S.slow.exponent i : ℝ)

def realLeftProfile (x : Args S ℝ) : Space S.left.count := fun i =>
  left S x i * boundedActionTime (realTimeArgument S x).1 (realTimeArgument S x).2 ^
    (S.leftPower i : ℝ)

def realRightProfile (x : Args S ℝ) : Space S.right.count := fun i =>
  right S x i * (boundedActionTime (realTimeArgument S x).1 (realTimeArgument S x).2 /
    boundedActionTime (realTimeArgument S x).1 1) ^ (S.rightPower i : ℝ)

def realSource (reference : ℝ) (x : Args S ℝ) :
    Space (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append (realSlowProfile S x) (realLeftProfile S x))
    (realRightProfile S x)) (fun _ : Fin 1 => reference + state S x)) (ordinary S x)

theorem timeArgument_real (x : Args S ℝ) :
    timeArgument S (complexify x) = actionComplexify (realTimeArgument S x) := rfl

theorem realTimeArgument_mem (x : Args S ℝ) (hx : complexify x ∈ controlDomain S) :
    realTimeArgument S x ∈ boundedActionTimeDomain ∧
      ((realTimeArgument S x).1, (1 : ℝ)) ∈ boundedActionTimeDomain := by
  have ht := (complexActionTimeDomain_real_iff (realTimeArgument S x)).mp hx.1
  have hfinal : finalArgument (timeArgument S (complexify x)) =
      actionComplexify ((realTimeArgument S x).1, (1 : ℝ)) := by
    simp [timeArgument_real, finalArgument, actionComplexify]
  refine ⟨ht, (complexActionTimeDomain_real_iff _).mp ?_⟩
  rw [← hfinal]
  exact hx.2

theorem slowProfile_real (x : Args S ℝ) (hx : complexify x ∈ controlDomain S) :
    slowProfile S (complexify x) = complexify (realSlowProfile S x) := by
  have ht := realTimeArgument_mem S x hx
  ext i
  unfold slowProfile realSlowProfile
  simp only [complexify]
  rw [Complex.ofReal_mul, timeArgument_real]
  split_ifs
  · rw [complexActionStartProfile_real _ _ ht.1]
    rfl
  · rw [rightPower_real _ _ ht.1 ht.2]
    rfl

theorem leftProfile_real (x : Args S ℝ) (hx : complexify x ∈ controlDomain S) :
    leftProfile S (complexify x) = complexify (realLeftProfile S x) := by
  have ht := realTimeArgument_mem S x hx
  ext i
  unfold leftProfile realLeftProfile
  simp only [complexify]
  rw [Complex.ofReal_mul, timeArgument_real, complexActionStartProfile_real _ _ ht.1]
  rfl

theorem rightProfile_real (x : Args S ℝ) (hx : complexify x ∈ controlDomain S) :
    rightProfile S (complexify x) = complexify (realRightProfile S x) := by
  have ht := realTimeArgument_mem S x hx
  ext i
  unfold rightProfile realRightProfile
  simp only [complexify]
  rw [Complex.ofReal_mul, timeArgument_real, rightPower_real _ _ ht.1 ht.2]
  rfl

theorem source_real (reference : ℝ) (x : Args S ℝ) (hx : complexify x ∈ controlDomain S) :
    source S reference (complexify x) = complexify (realSource S reference x) := by
  have hslow := slowProfile_real S x hx
  have hleft := leftProfile_real S x hx
  have hright := rightProfile_real S x hx
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simpa only [source, realSource, complexify, Fin.append_left, Fin.append_right] using congrFun hslow i
        · simpa only [source, realSource, complexify, Fin.append_left, Fin.append_right] using congrFun hleft i
      · simpa only [source, realSource, complexify, Fin.append_left, Fin.append_right] using congrFun hright i
    · simp [source, realSource, complexify, state, Complex.ofReal_add]
  · simp only [source, realSource, complexify, Fin.append_right, ordinary]

end Hilbert16.RawPackets.AdditiveBActionNormalization
