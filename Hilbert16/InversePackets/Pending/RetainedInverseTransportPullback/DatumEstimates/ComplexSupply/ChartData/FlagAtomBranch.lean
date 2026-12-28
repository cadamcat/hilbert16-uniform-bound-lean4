import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.FreeLogBranch
/-! # Chart flag atoms on a retained free-logarithm branch -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The chart logarithms depend only on the principal determination or the
continued free-logarithm branch, including when the other path fields differ.
Source: 03-separation.tex:78–86; 04-calculus.tex:141–173,663–674. -/
theorem flagLogarithms_of_sameFreeBranch {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (s t : FlagLift F)
    (h : s.map FreePath.freeLog = t.map FreePath.freeLog) :
    flagLogarithms E s = flagLogarithms E t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some Q => cases h
  | some P =>
    cases t with
    | none => cases h
    | some Q => exact flagLogarithms_of_sameFreeLog E P Q (Option.some.inj h)

/-- Every flag atom in the chart frame has the same representative function
on a retained free-logarithm branch. Backgrounds and cutoffs are independent
of the representative; logarithms use the chart's triangular formula.
Source: 04-calculus.tex:93–100,115–122,141–173,663–674. -/
theorem chartFlagAtom_values {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V) (c : PacketFlagAtom P.core) :
    ∀ r s : c.function.Representative,
      (c.function.tag r).map FreePath.freeLog = (c.function.tag s).map FreePath.freeLog →
      c.function.value r = c.function.value s := by
  cases c with
  | backgroundRaw node sign label =>
    simp only [PacketFlagAtom.function, PacketFlagAtom.toAtom, PacketAtom.function]
    rw [P.backgroundAtlas_frame]
    intro r s _
    rfl
  | background sign band node =>
    simp only [PacketFlagAtom.function, PacketFlagAtom.toAtom, PacketAtom.function]
    rw [P.core.background_raw_identity, P.backgroundAtlas_frame]
    intro r s _
    rfl
  | logarithm sign band node =>
    simp only [PacketFlagAtom.function, PacketFlagAtom.toAtom, PacketAtom.function]
    rw [P.logarithm_frame]
    intro r s h
    funext x
    exact congrFun (congrFun (flagLogarithms_of_sameFreeBranch E r s h) x) node
  | cutoff c =>
    intro r s _
    exact P.cutoff_values c r s

/-- The same retained free branch identifies the germs of all chart flag
atoms at the common independent input. No equality of the other free-path
fields is required. Source: 04-calculus.tex:223–241,663–674. -/
theorem chartFlagAtom_germs {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V) (c : PacketFlagAtom P.core)
    {s t : FlagLift F} {x y : ComplexSpace (n + k)}
    (h : s.map FreePath.freeLog = t.map FreePath.freeLog)
    (r : RepresentativeAt c.function s x) (r' : RepresentativeAt c.function t y) :
    c.function.value r.representative =ᶠ[𝓝 x] c.function.value r'.representative := by
  apply Filter.EventuallyEq.of_eq
  apply chartFlagAtom_values P c
  rw [r.same_lift, r'.same_lift]
  exact h

/-- In the canonical band determinations, the same returned continuation
identifies all chart flag germs with those at the original independent input.
This compares representatives on their existing domains; it does not assert
coverage of any raw function. Source: 04-calculus.tex:663–674,695–745. -/
theorem ComplexPacketLiftFamily.chartFlagAtom_branch_germs {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A₀ : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A₀ word E V)
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (P.data.plan R).working ι}
    {eval : ∀ i, PacketEvaluation P.core (A.test i)} {atoms : List (PacketAtom P.core)}
    {points : ι → ℂ} {control : ComplexPathLiftControl}
    (L : ComplexPacketLiftFamily A eval atoms points control)
    (i : ι) (band : Fin m) (c : PacketFlagAtom P.core)
    (r : RepresentativeAt c.function (flagBandLift (A.test i).path band)
      ((A.test i).input (points i)))
    (r' : RepresentativeAt c.function (flagBandLift (L.family.test i).path band)
      ((L.family.test i).input (points i))) :
    c.function.value r.representative =ᶠ[𝓝 ((A.test i).input (points i))]
      c.function.value r'.representative := by
  apply chartFlagAtom_germs P c ?_ r r'
  unfold flagBandLift
  split_ifs
  · rfl
  · exact congrArg some (L.freeLog i).symm

end Hilbert16.InversePackets.DatumEstimates
