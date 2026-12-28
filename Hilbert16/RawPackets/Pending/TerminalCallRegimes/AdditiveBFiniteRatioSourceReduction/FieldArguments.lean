import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LocalProfiles
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
/-! # Independent arguments of a local residual additive field

The endpoint layers, slow amplitudes, local action ratio, logarithmic
correction and ordinary field inputs occupy separate coordinates. Only
bounded powers of the positive local inverse enter the analytic field.
Source: 10-terminal.tex:521–555,973–1029; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

abbrev parameterCount (S : AdditiveBSpec) := S.slow.count + S.ordinaryDimension + 2
abbrev ordinaryCount (S : AdditiveBSpec) := S.left.count + S.right.count + parameterCount S
abbrev Args (S : AdditiveBSpec) (𝕜 : Type*) := Fin (2 + ordinaryCount S) → 𝕜

variable (S : AdditiveBSpec)

def pack {𝕜 : Type*} (t z : 𝕜) (E : Fin S.left.count → 𝕜)
    (H : Fin S.right.count → 𝕜) (χ : Fin S.slow.count → 𝕜)
    (η : Fin S.ordinaryDimension → 𝕜) (δ M : 𝕜) : Args S 𝕜 :=
  Fin.append ![t, z] (Fin.append (Fin.append E H) (Fin.append (Fin.append χ η) ![δ, M]))

def time {𝕜 : Type*} (x : Args S 𝕜) : 𝕜 := x (Fin.castAdd _ (0 : Fin 2))
def state {𝕜 : Type*} (x : Args S 𝕜) : 𝕜 := x (Fin.castAdd _ (1 : Fin 2))
def left {𝕜 : Type*} (x : Args S 𝕜) (i : Fin S.left.count) : 𝕜 :=
  x (Fin.natAdd 2 (Fin.castAdd _ (Fin.castAdd S.right.count i)))
def right {𝕜 : Type*} (x : Args S 𝕜) (i : Fin S.right.count) : 𝕜 :=
  x (Fin.natAdd 2 (Fin.castAdd _ (Fin.natAdd S.left.count i)))
def slow {𝕜 : Type*} (x : Args S 𝕜) (i : Fin S.slow.count) : 𝕜 :=
  x (Fin.natAdd 2 (Fin.natAdd (S.left.count + S.right.count)
    (Fin.castAdd 2 (Fin.castAdd S.ordinaryDimension i))))
def ordinary {𝕜 : Type*} (x : Args S 𝕜) (i : Fin S.ordinaryDimension) : 𝕜 :=
  x (Fin.natAdd 2 (Fin.natAdd (S.left.count + S.right.count)
    (Fin.castAdd 2 (Fin.natAdd S.slow.count i))))
def control {𝕜 : Type*} (x : Args S 𝕜) (i : Fin 2) : 𝕜 :=
  x (Fin.natAdd 2 (Fin.natAdd (S.left.count + S.right.count)
    (Fin.natAdd (S.slow.count + S.ordinaryDimension) i)))

@[simp] theorem time_pack {𝕜 : Type*} (t z : 𝕜) (E H χ η δ M) :
    time S (pack S t z E H χ η δ M) = t := by simp [time, pack]
@[simp] theorem state_pack {𝕜 : Type*} (t z : 𝕜) (E H χ η δ M) :
    state S (pack S t z E H χ η δ M) = z := by simp [state, pack]
@[simp] theorem left_pack {𝕜 : Type*} (t z : 𝕜) (E H χ η δ M) :
    left S (pack S t z E H χ η δ M) = E := by funext i; simp [left, pack]
@[simp] theorem right_pack {𝕜 : Type*} (t z : 𝕜) (E H χ η δ M) :
    right S (pack S t z E H χ η δ M) = H := by funext i; simp [right, pack]
@[simp] theorem slow_pack {𝕜 : Type*} (t z : 𝕜) (E H χ η δ M) :
    slow S (pack S t z E H χ η δ M) = χ := by funext i; simp [slow, pack]
@[simp] theorem ordinary_pack {𝕜 : Type*} (t z : 𝕜) (E H χ η δ M) :
    ordinary S (pack S t z E H χ η δ M) = η := by funext i; simp [ordinary, pack]
@[simp] theorem control_pack {𝕜 : Type*} (t z : 𝕜) (E H χ η δ M) :
    control S (pack S t z E H χ η δ M) = ![δ, M] := by funext i; simp [control, pack]

/-- Local controls and local time are independent of both endpoint layers. -/
def timeArgument (x : Args S ℂ) : (ℂ × ℂ) × ℂ :=
  ((control S x 0, control S x 1), time S x)

theorem analyticAt_timeArgument (x : Args S ℂ) : AnalyticAt ℂ (timeArgument S) x := by
  exact (((ContinuousLinearMap.proj _ : Args S ℂ →L[ℂ] ℂ).analyticAt x).prod
    ((ContinuousLinearMap.proj _ : Args S ℂ →L[ℂ] ℂ).analyticAt x)).prod
    ((ContinuousLinearMap.proj _ : Args S ℂ →L[ℂ] ℂ).analyticAt x)

def controlDomain : Set (Args S ℂ) := timeArgument S ⁻¹' profileDomain

theorem controlDomain_open : IsOpen (controlDomain S) :=
  profileDomain_open.preimage (continuous_iff_continuousAt.mpr fun x =>
    (analyticAt_timeArgument S x).continuousAt)

def slowProfile (x : Args S ℂ) : ComplexSpace S.slow.count := fun i =>
  slow S x i * if S.slow.exponent i < 0 then
    complexActionStartProfile (S.slow.exponent i : ℝ) (timeArgument S x)
  else rightPower (S.slow.exponent i : ℝ) (timeArgument S x)

def leftProfile (x : Args S ℂ) : ComplexSpace S.left.count := fun i =>
  left S x i * complexActionStartProfile (S.leftPower i : ℝ) (timeArgument S x)

def rightProfile (x : Args S ℂ) : ComplexSpace S.right.count := fun i =>
  right S x i * rightPower (S.rightPower i : ℝ) (timeArgument S x)

def source (reference : ℝ) (x : Args S ℂ) :
    ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append (slowProfile S x) (leftProfile S x))
    (rightProfile S x)) (fun _ : Fin 1 => (reference : ℂ) + state S x)) (ordinary S x)

theorem analyticAt_slowProfile (x : Args S ℂ) (hx : x ∈ controlDomain S) :
    AnalyticAt ℂ (slowProfile S) x := by
  apply AnalyticAt.pi
  intro i
  have hi : AnalyticAt ℂ (fun y : Args S ℂ => slow S y i) x :=
    (ContinuousLinearMap.proj _ : Args S ℂ →L[ℂ] ℂ).analyticAt x
  unfold slowProfile
  split_ifs
  · exact hi.mul ((analyticOnNhd_complexActionStartProfile _ _ hx.1).comp
      (analyticAt_timeArgument S x))
  · exact hi.mul ((analyticOnNhd_rightPower _ _ hx).comp (analyticAt_timeArgument S x))

theorem analyticAt_leftProfile (x : Args S ℂ) (hx : x ∈ controlDomain S) :
    AnalyticAt ℂ (leftProfile S) x := by
  apply AnalyticAt.pi
  intro i
  exact ((ContinuousLinearMap.proj _ : Args S ℂ →L[ℂ] ℂ).analyticAt x).mul
    ((analyticOnNhd_complexActionStartProfile _ _ hx.1).comp (analyticAt_timeArgument S x))

theorem analyticAt_rightProfile (x : Args S ℂ) (hx : x ∈ controlDomain S) :
    AnalyticAt ℂ (rightProfile S) x := by
  apply AnalyticAt.pi
  intro i
  exact ((ContinuousLinearMap.proj _ : Args S ℂ →L[ℂ] ℂ).analyticAt x).mul
    ((analyticOnNhd_rightPower _ _ hx).comp (analyticAt_timeArgument S x))

theorem analyticAt_source (reference : ℝ) (x : Args S ℂ) (hx : x ∈ controlDomain S) :
    AnalyticAt ℂ (source S reference) x := by
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simpa only [source, Fin.append_left, Fin.append_right] using
            analyticAt_pi_iff.mp (analyticAt_slowProfile S x hx) i
        · simpa only [source, Fin.append_left, Fin.append_right] using
            analyticAt_pi_iff.mp (analyticAt_leftProfile S x hx) i
      · simpa only [source, Fin.append_left, Fin.append_right] using
          analyticAt_pi_iff.mp (analyticAt_rightProfile S x hx) i
    · simp only [source, Fin.append_left, Fin.append_right]
      exact analyticAt_const.add
        ((ContinuousLinearMap.proj _ : Args S ℂ →L[ℂ] ℂ).analyticAt x)
  · simp only [source, Fin.append_right, ordinary]
    exact (ContinuousLinearMap.proj _ : Args S ℂ →L[ℂ] ℂ).analyticAt x

end Hilbert16.RawPackets.AdditiveBActionNormalization
