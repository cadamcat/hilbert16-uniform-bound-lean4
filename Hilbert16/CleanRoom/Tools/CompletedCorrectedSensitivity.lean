import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedTransfer
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CompletedCorrectionDerivative
import Hilbert16.CleanRoom.Tools.CompletedLogSensitivity
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthDerivative
import Hilbert16.CleanRoom.WidthScale
/-! # The initial logarithmic sensitivity under a relative correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : Endpoint source} {w : StageWidth X} {f : X.Expression}

/-- The actual width formula with a relative correction is the
product of its original width and the correction. -/
theorem corrected_value (w : StageWidth X) (f : X.Expression) (x : Space (X.n+X.k)) :
    (w.corrected (some f)).current X x = w.current X x * X.history.value f x := by
  simp only [corrected,current,formula,StageHistory.value,PacketFormula.value,PacketFormula.eval]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The logarithmic partial of a relative corrected width is the sum
of the original logarithmic partial and the correction's logarithmic
partial at the actual cofinal references. -/
theorem corrected_logDerivative (reg : w.Regular X) (correction : Correction X (some f))
    (calculus : Packages.FormulaPacketClosure source) (ξ : Fin (X.n+X.k)) :
    ∀ᶠ a in atTop,
      fderiv ℝ (Real.log ∘ (w.corrected (some f)).current X) (X.anchors.point a) (Pi.single ξ 1) =
        fderiv ℝ (Real.log ∘ w.current X) (X.anchors.point a) (Pi.single ξ 1) +
        fderiv ℝ (Real.log ∘ X.history.value f) (X.anchors.point a) (Pi.single ξ 1) := by
  let x := X.anchors.point
  have track : Tracks X.anchors.point X.b x id := Tracks.self tendsto_id X.anchors.ordinary_converges
  have inside : ∀ᶠ a in atTop, x a ∈ X.field.core.realDomain := Eventually.of_forall X.anchors.admissible
  have free : ∀ᶠ a in atTop, x a ∈ frozenSlice id x a := Eventually.of_forall fun a => frozenSlice_anchor _ _ _
  have near : Tendsto (fun a => x a - x a) atTop (𝓝 0) := by simp
  obtain ⟨posW,_⟩ := reg.vanishes
  obtain ⟨unit,analytic,_⟩ := correction.analytic_limit_and_logDerivative calculus ξ
  filter_upwards [reg.derivative_segment calculus (power := 1) (by decide) track inside free near one_pos,
    posW,unit.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),analytic] with a raw pos₀ pos₁ an
  have rawAnalytic : AnalyticAt ℝ (w.current X) (x a) := by simpa only [pow_one] using raw.1
  have posW' : ∀ᶠ y in 𝓝 (x a), 0 < w.current X y := rawAnalytic.continuousAt.eventually (lt_mem_nhds pos₀)
  have posF' : ∀ᶠ y in 𝓝 (x a), 0 < X.history.value f y := an.continuousAt.eventually (lt_mem_nhds pos₁)
  have eq : Real.log ∘ (w.corrected (some f)).current X =ᶠ[𝓝 (x a)]
      fun y => Real.log (w.current X y) + Real.log (X.history.value f y) := by
    filter_upwards [posW',posF'] with y py pf
    change Real.log ((w.corrected (some f)).current X y) = _
    rw [corrected_value w f y,Real.log_mul py.ne' pf.ne']
  have d₀ := (Real.differentiableAt_log pos₀.ne').comp (x a) rawAnalytic.differentiableAt
  have d₁ := (Real.differentiableAt_log pos₁.ne').comp (x a) an.differentiableAt
  rw [eq.fderiv_eq]
  change (fderiv ℝ ((Real.log ∘ w.current X) + (Real.log ∘ X.history.value f)) (x a)) (Pi.single ξ 1) = _
  rw [(d₀.hasFDerivAt.add d₁.hasFDerivAt).fderiv,ContinuousLinearMap.add_apply]

/-- The absolute normalized direct partial of the corrected width
has the same limit as that of the original width. A direct lower
bound of one retains a margin of one half under the correction. -/
theorem corrected_chain_ratio (reg : w.Regular X) (correction : Correction X (some f))
    (calculus : Packages.FormulaPacketClosure source) (ξ : Fin (X.n+X.k)) (node : Fin r ↪o Fin X.m) :
    let direct (v : StageWidth X) a := fderiv ℝ (Real.log ∘ v.current X) (X.anchors.point a) (Pi.single ξ 1)
    let size a := ∏ i, X.field.scale (X.anchors.point a) (node i)
    (Tendsto (fun a => |direct (w.corrected (some f)) a| / size a) atTop (𝓝 1) ↔
      Tendsto (fun a => |direct w a| / size a) atTop (𝓝 1)) ∧
    ((∀ᶠ a in atTop, 1 ≤ |direct w a|) → ∀ᶠ a in atTop, 1/2 ≤ |direct (w.corrected (some f)) a|) := by
  let direct (v : StageWidth X) a := fderiv ℝ (Real.log ∘ v.current X) (X.anchors.point a) (Pi.single ξ 1)
  let size (a : ℕ) := ∏ i, X.field.scale (X.anchors.point a) (node i)
  let perturb (a : ℕ) := fderiv ℝ (Real.log ∘ X.history.value f) (X.anchors.point a) (Pi.single ξ 1)
  have vanish : Tendsto perturb atTop (𝓝 0) := correction.log_derivative_zero calculus ξ
  have same := corrected_logDerivative reg correction calculus ξ
  have large (j : Fin X.m) : Tendsto (fun a => X.field.scale (X.anchors.point a) j) atTop atTop := by
    apply (X.anchors.flag.diverges j).congr
    intro a
    change X.anchors.flag.scale a j = (X.slots 0).scale (X.anchors.point a) j
    rw [RealPacketField.scale,dite_eq_left (X.anchors.admissible a)]
    exact X.anchors.flag_scale a j
  have product := scale_product_lower large node
  have small : Tendsto (fun a => |direct (w.corrected (some f)) a| / size a - |direct w a| / size a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun a => |perturb a|) atTop (𝓝 0) by simpa only [abs_zero] using vanish.abs)
    filter_upwards [same,product] with a ha hp
    change 1 ≤ size a at hp
    change direct (w.corrected (some f)) a = direct w a + perturb a at ha
    rw [Real.norm_eq_abs,ha,← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le hp)]
    have bound := abs_abs_sub_abs_le_abs_sub (direct w a + perturb a) (direct w a)
    rw [add_sub_cancel_left] at bound
    exact (div_le_div_of_nonneg_right bound (zero_le_one.trans hp)).trans (div_le_self (abs_nonneg _) hp)
  refine ⟨⟨fun h => ?_,fun h => ?_⟩,?_⟩
  · change Tendsto (fun a => |direct (w.corrected (some f)) a| / size a) atTop (𝓝 1) at h
    change Tendsto (fun a => |direct w a| / size a) atTop (𝓝 1)
    have limit := h.sub small
    simpa only [sub_zero,sub_sub_cancel] using limit
  · change Tendsto (fun a => |direct w a| / size a) atTop (𝓝 1) at h
    change Tendsto (fun a => |direct (w.corrected (some f)) a| / size a) atTop (𝓝 1)
    have limit := small.add h
    simpa only [zero_add,sub_add_cancel] using limit
  · intro lower
    filter_upwards [lower,same,vanish.abs.eventually (gt_mem_nhds (by norm_num : (|0|:ℝ)<1/2))] with a hl ha hv
    change direct (w.corrected (some f)) a = direct w a + perturb a at ha
    change 1/2 ≤ |direct (w.corrected (some f)) a|
    rw [ha]
    have bound := abs_abs_sub_abs_le_abs_sub (direct w a + perturb a) (direct w a)
    rw [add_sub_cancel_left] at bound
    linarith [(abs_le.mp bound).1]

#print axioms corrected_value
#print axioms corrected_logDerivative
#print axioms corrected_chain_ratio

end Hilbert16.CleanRoom.Width
