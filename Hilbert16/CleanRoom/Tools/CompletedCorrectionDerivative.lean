import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReadback
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.Tools.RegimeIndependentAdmissibility
import Hilbert16.CleanRoom.Tools.RestrictionEquation
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The negligible derivative of a relative correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : Endpoint source} {f : X.Expression}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A relative correction has ordinary coefficient one in both
signs. Its admitted expression minus one is therefore strictly
positive in order, and its full independent derivative tends to zero
on its own actual reference regime. -/
theorem Correction.analytic_limit_and_logDerivative (correction : Correction X (some f))
    (calculus : Packages.FormulaPacketClosure source) (ξ : Fin (X.n+X.k)) :
    Tendsto (X.history.value f ∘ X.anchors.point) atTop (𝓝 1) ∧
      (∀ᶠ a in atTop, AnalyticAt ℝ (X.history.value f) (X.anchors.point a)) ∧
      Tendsto (fun a => fderiv ℝ (Real.log ∘ X.history.value f) (X.anchors.point a) (Pi.single ξ 1)) atTop (𝓝 0) := by
  obtain ⟨g,same,adm,ok,pos,coeff⟩ := correction
  obtain rfl := eq_of_heq same
  obtain ⟨ok₀,result,pay⟩ := (calculus.1 X).1 g adm
  obtain ⟨_,⟨L⟩⟩ := pay pos
  have actual := result.anchor_limit L
  rw [coeff true] at actual
  have one : Tendsto (fun a => X.history.value g (X.anchors.point a)) atTop (𝓝 1) := by
    have read := Complex.continuous_re.continuousAt.tendsto.comp actual
    exact read.congr fun a => by rfl
  let difference : X.Expression := .add g (.const (-1))
  have admD : Stage.wellFormed X.slots X.anchors difference := ⟨adm,trivial⟩
  obtain ⟨okD,_,_⟩ := (calculus.1 X).1 difference admD
  let D := (X.history.packet difference).get okD
  have readD : PacketFormula.interpret X.slots X.anchors (.add g (.const (-1))) = some D := (Option.some_get okD).symm
  obtain ⟨out,computed,hOut⟩ := Option.map_eq_some_iff.mp readD
  let S := PacketFormula.CurrentState.initial X.slots X.anchors
  obtain ⟨left,right,hLeft,hRight,formal⟩ := PacketFormula.add_read X.slots computed
  let C := right.result left.change.next
  have readLeft : g.interpret X.slots X.anchors = some (left.result S) := by
    change Option.map (PacketFormula.CurrentState.Execution.result S)
      (PacketFormula.interpretOn X.slots g S) = some (left.result S)
    rw [hLeft]
    rfl
  have leftEq : left.result S = (X.history.packet g).get ok :=
    Option.some.inj (readLeft.symm.trans (Option.some_get ok).symm)
  have formal' (sign : Bool) : (D.core.tree.array sign).toHahnSeries =
      (((X.history.packet g).get ok).core.tree.array sign).toHahnSeries + (C.core.tree.array sign).toHahnSeries := by
    rw [← hOut,formal sign]
    change ((left.result S).core.tree.array sign).toHahnSeries + _ = _
    rw [leftEq]
    rfl
  have posC := PacketFormula.positive_const_on X.slots (-1) hRight
  have posD := PacketFormula.positive_of_add formal' pos posC
  have negOne (sign : Bool) : (C.core.tree.array sign).coeff 0 = -1 := by
    rw [PacketFormula.const_coefficient_on X.slots (-1) hRight sign]
    apply Subtype.ext
    change ((fun _ : Space X.n => ((-1 : ℝ) : ℂ)) : Germ (𝓝 X.b) ℂ) = -1
    rw [← Germ.coe_one,← Germ.coe_neg]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun _ => by simp
  have strict : PacketFormula.StrictArray D := by
    intro sign μ le
    rcases le.eq_or_lt with rfl | lt
    · change (D.core.tree.array sign).toHahnSeries.coeff 0 = 0
      rw [formal' sign,HahnSeries.coeff_add]
      change (((X.history.packet g).get ok).core.tree.array sign).coeff 0 + (C.core.tree.array sign).coeff 0 = 0
      rw [coeff,negOne,add_neg_cancel]
    · exact posD sign μ lt
  let x := X.anchors.point
  have track : Tracks X.anchors.point X.b x id := Tracks.self tendsto_id X.anchors.ordinary_converges
  have inside : ∀ᶠ a in atTop, x a ∈ X.field.core.realDomain := Eventually.of_forall X.anchors.admissible
  have free : ∀ᶠ a in atTop, x a ∈ frozenSlice id x a := Eventually.of_forall fun a => frozenSlice_anchor _ _ _
  have near : Tendsto (fun a => x a-x a) atTop (𝓝 0) := by simp
  have smooth (ε : ℝ) (positive : 0 < ε) : ∀ᶠ a in atTop, AnalyticAt ℝ (X.history.value g) (x a) ∧
      ‖fderiv ℝ (X.history.value g) (x a)‖ ≤ ε := by
    have equality : X.history.value g = fun x => X.history.value difference x + 1 := by
      funext y
      simp only [StageHistory.value,PacketFormula.value,difference,PacketFormula.eval]
      ring
    filter_upwards [X.history.strict_derivative_segment difference okD strict track inside free near positive] with a ha
    obtain ⟨analytic,bound⟩ := ha _ (left_mem_segment ℝ _ _)
    have new := analytic.add (analyticAt_const : AnalyticAt ℝ (fun _ : Space (X.n+X.k) => (1:ℝ)) (x a))
    have deriv := analytic.differentiableAt.hasFDerivAt.add_const (1:ℝ)
    rw [equality,deriv.fderiv]
    exact ⟨new,bound⟩
  have small : Tendsto (fun a => fderiv ℝ (X.history.value g) (x a) (Pi.single ξ 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [smooth (ε/2) (half_pos hε)] with a ha
    rw [dist_zero_right]
    have b := (fderiv ℝ (X.history.value g) (x a)).le_opNorm (Pi.single ξ 1)
    simp only [Pi.norm_single,norm_one,mul_one] at b
    exact (b.trans ha.2).trans_lt (half_lt_self hε)
  have inv : Tendsto (fun a => (X.history.value g (x a))⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using one.inv₀ (one_ne_zero : (1:ℝ) ≠ 0)
  have combined : Tendsto (fun a => (X.history.value g (x a))⁻¹ * fderiv ℝ (X.history.value g) (x a) (Pi.single ξ 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using inv.mul small
  refine ⟨one,(smooth 1 one_pos).mono fun _ h => h.1,combined.congr' ?_⟩
  · filter_upwards [smooth 1 one_pos,one.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with a smooth pos
    change 0 < X.history.value g (x a) at pos
    have derivative := (Real.hasDerivAt_log pos.ne').comp_hasFDerivAt (x a) smooth.1.differentiableAt.hasFDerivAt
    change _ = fderiv ℝ (Real.log ∘ X.history.value g) (x a) (Pi.single ξ 1)
    rw [derivative.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]

/-- The logarithmic partial of the actual relative correction tends
to zero on the selected completed references. -/
theorem Correction.log_derivative_zero (correction : Correction X (some f))
    (calculus : Packages.FormulaPacketClosure source) (ξ : Fin (X.n+X.k)) :
    Tendsto (fun a => fderiv ℝ (Real.log ∘ X.history.value f) (X.anchors.point a) (Pi.single ξ 1)) atTop (𝓝 0) :=
  (correction.analytic_limit_and_logDerivative calculus ξ).2.2

#print axioms Correction.analytic_limit_and_logDerivative
#print axioms Correction.log_derivative_zero

end Hilbert16.CleanRoom
