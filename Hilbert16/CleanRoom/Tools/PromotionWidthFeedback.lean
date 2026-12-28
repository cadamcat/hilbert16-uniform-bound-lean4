import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegularFloors
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthContraction
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The physical feedback on a regular strict width

The product of a width with its logarithmic derivative is its
ordinary derivative. The strict computed packet has small first
jets at the selected anchors, so this feedback tends to zero.
Source: `05-elimination.tex:120–135,156–175`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width.Regular

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} {w : StageWidth I}

/-- The actual strict scalar has a vanishing first derivative at
the anchors. This applies to every independent input direction. -/
theorem derivative_tends_zero (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular I) : Tendsto (fun a => ‖fderiv ℝ (w.current I) (I.anchors.point a)‖) atTop (𝓝 0) := by
  obtain ⟨ok,_,_⟩ := (calculus.1 I).1 w.formula reg.admissible
  have strict := reg.strict_coefficients (Option.some_get ok).symm
  let x := I.anchors.point
  have track : Tracks I.anchors.point I.b x id := Tracks.self tendsto_id I.anchors.ordinary_converges
  have inside : ∀ᶠ a in atTop, x a ∈ I.field.core.realDomain := Eventually.of_forall I.anchors.admissible
  have free : ∀ᶠ a in atTop, x a ∈ frozenSlice id x a :=
    Eventually.of_forall fun a => frozenSlice_anchor _ _ _
  have near : Tendsto (fun a => x a-x a) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Space (I.n+I.k))) atTop (𝓝 0))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have small := I.history.strict_derivative_segment w.formula ok strict track inside free near (half_pos hε)
  filter_upwards [small] with a ha
  have bound := (ha (x a) (left_mem_segment ℝ _ _)).2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact bound.trans_lt (half_lt_self hε)

/-- The actual width times its logarithmic derivative in any
physical input direction tends to zero. -/
theorem feedback_tends_zero (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular I) (z : Fin (I.n+I.k)) :
    Tendsto ((fun x => w.current I x * fderiv ℝ (Real.log ∘ w.current I) x (Pi.single z 1)) ∘ I.anchors.point)
      atTop (𝓝 0) := by
  obtain ⟨ok,_,_⟩ := (calculus.1 I).1 w.formula reg.admissible
  have strict := reg.strict_coefficients (Option.some_get ok).symm
  let x := I.anchors.point
  have track : Tracks I.anchors.point I.b x id := Tracks.self tendsto_id I.anchors.ordinary_converges
  have inside : ∀ᶠ a in atTop, x a ∈ I.field.core.realDomain := Eventually.of_forall I.anchors.admissible
  have free : ∀ᶠ a in atTop, x a ∈ frozenSlice id x a :=
    Eventually.of_forall fun a => frozenSlice_anchor _ _ _
  have near : Tendsto (fun a => x a-x a) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Space (I.n+I.k))) atTop (𝓝 0))
  have analytic := I.history.strict_derivative_segment w.formula ok strict track inside free near one_pos
  have positive := reg.vanishes.1
  apply squeeze_zero_norm' _ (reg.derivative_tends_zero calculus)
  filter_upwards [analytic,positive] with a ha hp
  have diff := (ha (x a) (left_mem_segment ℝ _ _)).1.differentiableAt
  have logarithm := (diff.hasFDerivAt.log hp.ne').fderiv
  have eq : w.current I (x a) * fderiv ℝ (Real.log ∘ w.current I) (x a) (Pi.single z 1) =
      fderiv ℝ (w.current I) (x a) (Pi.single z 1) := by
    rw [show fderiv ℝ (Real.log ∘ w.current I) (x a) = (w.current I (x a))⁻¹ • fderiv ℝ (w.current I) (x a) from logarithm]
    rw [ContinuousLinearMap.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  change ‖w.current I (x a) * fderiv ℝ (Real.log ∘ w.current I) (x a) (Pi.single z 1)‖ ≤ _
  rw [eq]
  calc _ ≤ ‖fderiv ℝ (w.current I) (x a)‖ * ‖(Pi.single z 1 : Space (I.n+I.k))‖ :=
      (fderiv ℝ (w.current I) (x a)).le_opNorm _
    _ = _ := by rw [Pi.norm_single,norm_one,mul_one]

#print axioms derivative_tends_zero
#print axioms feedback_tends_zero

end Hilbert16.CleanRoom.Width.Regular
