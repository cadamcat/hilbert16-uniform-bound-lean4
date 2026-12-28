import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Pending.DomainGood
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
/-!
# Explicit stable specs of a root branch with nonzero time exponent

In the normalized clock `s = (A - q) / S` of a bounded-ratio passage the
additive equation reads `v_s = σ S v + M (y + δ)⁻¹ ĝ(ω, Y, v)`, where
`y + δ log y = 1 + M s`, the negative profiles are `χ_j y^{e_j}`, the positive
ones `χ_j (y / (1 + M))^{e_j}`, and `γ / w = δ / y`. Orienting `s` in the
damped direction gives a stable one-rate model with parameters
`η = (ω, χ, δ, M)`. Its spec is explicit: the field is the holomorphic
forcing on a fixed complex room (`t` within `1/32` of `[0, 1]`, the state in
half the room of the form, `η` in a small ball around a center), with bound
`16` times the bound of the remainder; so its room data depend only on the
remainder bound, the room of the form and the dimensions.
Source: 10-terminal.tex:331–349; 07-regular.tex:41–45.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalModels
  Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- An explicit stable spec of a branch: its center and orientation. -/
abbrev StSpecData (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) :=
  Bool × StCenter Fm hlam

/-- The holomorphic forcing of an explicit stable spec on its complex room. -/
def nzStableField (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (rev : Bool)
    (C : StCenter Fm hlam) : BoundedAnalyticField (2 + StDim N) where
  domain := stDom Fm hlam C.pt
  domain_open := stDom_open Fm hlam C.pt
  value := slowComplexActionForcing rev (nzExp N hlam) Fm.remA
  analytic := fun x hx =>
    analyticOnNhd_slowComplexActionForcing rev (nzExp N hlam) Fm.remA x
      (stDom_good Fm hlam rev C hx).1
  bound := 16 * Fm.remA.bound
  bound_positive := by have := Fm.remA.bound_positive; positivity
  bounded := fun x hx => (stDom_good Fm hlam rev C hx).2
  real_values := fun x hx =>
    slowComplexActionForcing_real_values rev (nzExp N hlam) Fm.remA x
      (stDom_good Fm hlam rev C hx).1

/-- The explicit stable spec of a branch with orientation `rev` and center `C`. -/
def nzStableSpec (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (rev : Bool)
    (C : StCenter Fm hlam) : StableSpec where
  ordinaryDimension := StDim N
  field := nzStableField Fm hlam rev C
  stateRadius := Fm.radius / 2
  stateRadius_positive := by linarith [Fm.radius_positive]
  parameterCenter := C.pt
  parameterRadius := stParamR Fm hlam
  parameterRadius_positive := stParamR_pos Fm hlam
  timeSlack := 1 / 32
  timeSlack_positive := by norm_num
  larger_room := fun t v η ht hv hη => stDom_of_blocks Fm hlam C.pt ht hv hη

/-- The room data of the explicit stable specs of a branch. -/
def nzStRoomData (Fm : SimpleNonzeroForm N) : StableRoomData where
  boundRatio := 16 * Fm.remA.bound / (Fm.radius / 2)
  ordinaryDimension := StDim N
  timeSlack := 1 / 32

theorem stableRoomData_nzStableSpec (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (rev : Bool) (C : StCenter Fm hlam) :
    stableRoomData (nzStableSpec Fm hlam rev C) = nzStRoomData Fm := rfl

end Hilbert16.BoxKernels
