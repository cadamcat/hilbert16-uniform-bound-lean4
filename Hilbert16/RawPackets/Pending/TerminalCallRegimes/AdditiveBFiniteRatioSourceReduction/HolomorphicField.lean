import Mathlib.Topology.ContinuousOn
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldReal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LocalProfiles
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
/-! # The bounded holomorphic field of an independent additive segment

The source field is pulled back with its full independent layers and signed
profile powers. A restriction to a bounded open value range keeps a uniform
bound while preserving the original formula on that range.
Source: 10-terminal.tex:521–555,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels

variable (S : AdditiveBSpec)

abbrev ProfileTuple := ComplexSpace S.slow.count × ComplexSpace S.left.count ×
  ComplexSpace S.right.count × ℂ × ComplexSpace S.ordinaryDimension

def box : Set (ProfileTuple S) := {y |
  ‖y.1‖ < S.profileRadius ∧ ‖y.2.1‖ < S.profileRadius ∧
  ‖y.2.2.1‖ < S.profileRadius ∧ ‖y.2.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius ∧
  ‖y.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius}

theorem box_open : IsOpen (box S) := by
  have hX : Continuous (fun y : ProfileTuple S => ‖y.1‖) := by fun_prop
  have hE : Continuous (fun y : ProfileTuple S => ‖y.2.1‖) := by fun_prop
  have hH : Continuous (fun y : ProfileTuple S => ‖y.2.2.1‖) := by fun_prop
  have hz : Continuous (fun y : ProfileTuple S => ‖y.2.2.2.1 - (S.stateCenter : ℂ)‖) := by fun_prop
  have hη : Continuous (fun y : ProfileTuple S => ‖y.2.2.2.2 - complexify S.parameterCenter‖) := by fun_prop
  exact (isOpen_lt hX continuous_const).inter
    ((isOpen_lt hE continuous_const).inter ((isOpen_lt hH continuous_const).inter
      ((isOpen_lt hz continuous_const).inter (isOpen_lt hη continuous_const))))

def profileTuple (reference : ℝ) (x : Args S ℂ) : ProfileTuple S :=
  (slowProfile S x, leftProfile S x, rightProfile S x,
    (reference : ℂ) + state S x, ordinary S x)

theorem analyticAt_profileTuple (reference : ℝ) (x : Args S ℂ)
    (hx : x ∈ controlDomain S) : AnalyticAt ℂ (profileTuple S reference) x := by
  exact (analyticAt_slowProfile S x hx).prod ((analyticAt_leftProfile S x hx).prod
    ((analyticAt_rightProfile S x hx).prod
      ((analyticAt_const.add ((ContinuousLinearMap.proj _ : Args S ℂ →L[ℂ] ℂ).analyticAt x)).prod
        (AnalyticAt.pi fun i => (ContinuousLinearMap.proj _ : Args S ℂ →L[ℂ] ℂ).analyticAt x))))

def sourceDomain (reference : ℝ) : Set (Args S ℂ) :=
  controlDomain S ∩ profileTuple S reference ⁻¹' box S

theorem sourceDomain_open (reference : ℝ) : IsOpen (sourceDomain S reference) := by
  have hc : ContinuousOn (profileTuple S reference) (controlDomain S) :=
    fun x hx => (analyticAt_profileTuple S reference x hx).continuousAt.continuousWithinAt
  exact ContinuousOn.isOpen_inter_preimage hc (controlDomain_open S) (box_open S)

theorem source_mem (reference : ℝ) {x : Args S ℂ} (hx : x ∈ sourceDomain S reference) :
    source S reference x ∈ S.field.domain :=
  S.larger_room _ _ _ _ _ hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2

/-- The exact action coefficient multiplies the same original field. -/
def rawValue (reference : ℝ) (x : Args S ℂ) : ℂ :=
  speed (timeArgument S x) * S.field.value (source S reference x)

theorem analyticOnNhd_rawValue (reference : ℝ) :
    AnalyticOnNhd ℂ (rawValue S reference) (sourceDomain S reference) := by
  intro x hx
  exact ((analyticOnNhd_speed _ hx.1.1).comp (analyticAt_timeArgument S x)).mul
    ((S.field.analytic _ (source_mem S reference hx)).comp (analyticAt_source S reference x hx.1))

theorem rawValue_real_values (reference : ℝ) (x : Args S ℝ)
    (hx : complexify x ∈ sourceDomain S reference) :
    (rawValue S reference (complexify x)).im = 0 := by
  have hsource := source_real S reference x hx.1
  have hfield : S.field.value (source S reference (complexify x)) =
      (S.field.realValue (realSource S reference x) : ℂ) := by
    rw [hsource]
    apply Complex.ext
    · rfl
    · exact S.field.real_values _ (by
        change complexify (realSource S reference x) ∈ S.field.domain
        rw [← hsource]
        exact source_mem S reference hx)
  rw [rawValue, timeArgument_real, speed_real _ (realTimeArgument_mem S x hx.1).1, hfield]
  simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_mul, add_zero]

theorem leftProfile_zero {x : Args S ℂ} (h : left S x = 0) : leftProfile S x = 0 := by
  ext i
  simp [leftProfile, h]

theorem rightProfile_zero {x : Args S ℂ} (h : right S x = 0) : rightProfile S x = 0 := by
  ext i
  simp [rightProfile, h]

theorem rawValue_zero (reference : ℝ) {x : Args S ℂ} (hx : x ∈ sourceDomain S reference)
    (hleft : left S x = 0) (hright : right S x = 0) : rawValue S reference x = 0 := by
  have hz := S.zero_fast (slowProfile S x) ((reference : ℂ) + state S x) (ordinary S x)
    hx.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2
  unfold rawValue source
  rw [leftProfile_zero S hleft, rightProfile_zero S hright, hz, mul_zero]

/-- The total field vanishes at zero layers even away from the analytic room. -/
def value (reference : ℝ) (x : Args S ℂ) : ℂ := by
  classical
  exact if x ∈ sourceDomain S reference then rawValue S reference x else 0

theorem value_eq (reference : ℝ) {x : Args S ℂ} (hx : x ∈ sourceDomain S reference) :
    value S reference x = rawValue S reference x := by
  classical
  exact if_pos hx

theorem value_zero (reference : ℝ) {x : Args S ℂ}
    (hleft : left S x = 0) (hright : right S x = 0) : value S reference x = 0 := by
  classical
  by_cases hx : x ∈ sourceDomain S reference
  · rw [value_eq S reference hx, rawValue_zero S reference hx hleft hright]
  · exact if_neg hx

theorem analyticOnNhd_value (reference : ℝ) :
    AnalyticOnNhd ℂ (value S reference) (sourceDomain S reference) := by
  intro x hx
  apply (analyticOnNhd_rawValue S reference x hx).congr
  filter_upwards [(sourceDomain_open S reference).mem_nhds hx] with y hy
  exact (value_eq S reference hy).symm

/-- A fixed bounded open value range contains every zero-layer baseline. -/
def fieldDomain (reference : ℝ) : Set (Args S ℂ) :=
  sourceDomain S reference ∩ rawValue S reference ⁻¹' Metric.ball 0 1

theorem fieldDomain_open (reference : ℝ) : IsOpen (fieldDomain S reference) := by
  have hc : ContinuousOn (rawValue S reference) (sourceDomain S reference) :=
    fun x hx => (analyticOnNhd_rawValue S reference x hx).continuousAt.continuousWithinAt
  exact ContinuousOn.isOpen_inter_preimage hc (sourceDomain_open S reference) Metric.isOpen_ball

/-- The exact original forcing on a bounded holomorphic independent room. -/
def field (reference : ℝ) : BoundedAnalyticField (2 + ordinaryCount S) where
  domain := fieldDomain S reference
  domain_open := fieldDomain_open S reference
  value := value S reference
  analytic := fun x hx => analyticOnNhd_value S reference x hx.1
  bound := 1
  bound_positive := zero_lt_one
  bounded := fun x hx => by
    rw [value_eq S reference hx.1]
    have hcap : dist (rawValue S reference x) 0 < 1 := hx.2
    exact (by simpa only [dist_zero_right] using hcap : ‖rawValue S reference x‖ < 1).le
  real_values := fun x hx => by
    rw [value_eq S reference hx.1]
    exact rawValue_real_values S reference x hx.1

end Hilbert16.RawPackets.AdditiveBActionNormalization
