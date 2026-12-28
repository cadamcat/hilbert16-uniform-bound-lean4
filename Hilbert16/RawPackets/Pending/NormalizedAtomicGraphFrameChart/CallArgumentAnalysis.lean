import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ArgumentRoomReaders
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearPrimaryInputs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ModelLinearReadings
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Analytic call readings and their actual primary clocks -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The retained affine reconstruction is analytic on independent inputs. -/
theorem retainedAffineMap_analytic {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit) :
    AnalyticOnNhd ℝ (retainedAffineMap D E C) C.domain := by
  intro x hx
  refine (D.coordinateChange.symm.analyticAt _).comp ?_
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact ((ContinuousLinearMap.proj (E.oldNode j) : Space E.scaleCount →L[ℝ] ℝ).analyticAt _).comp
      (C.scale_analytic x hx)
  · simp only [Fin.append_right]
    exact (ContinuousLinearMap.proj (Fin.castAdd E.freeCount (E.retainedOrdinary j)) :
      Space (E.ordinaryCount + E.freeCount) →L[ℝ] ℝ).analyticAt x

/-- The actual primitive argument tuple is analytic before any graph ties. -/
theorem retained_call_arguments_analytic {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (P : PrimitiveCall d) :
    AnalyticOnNhd ℝ (fun x => P.arguments (retainedAffineMap D E C x)) C.domain := by
  intro x hx
  exact ((primitiveArgumentLinear P).analyticAt _).comp (retainedAffineMap_analytic D E C x hx)

/-- A divergent actual call clock supplies its own primary combination on
the same chart and on its whole independent domain.
Source: 11-counting.tex:838–854. -/
theorem retained_call_primary {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ t ∈ C.ordinaryDomain, ‖t‖ ≤ M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) = input (φ q))
    (P : PrimitiveCall d) (j : Fin 2)
    (hdiverges : Tendsto (fun q => P.primitive.model.clock j (P.arguments (input q))) atTop atTop) :
    ∃ primary : PrimaryCombination C,
      ∀ x, primary.eval x = P.primitive.model.clock j (P.arguments (retainedAffineMap D E C x)) := by
  let L := (primitiveClockLinear P.primitive.model j).comp (primitiveArgumentLinear P)
  have hdiv : Tendsto (fun q => L (retainedAffineMap D E C (C.reference q))) atTop atTop := by
    simpa only [hhit, L, ContinuousLinearMap.comp_apply, primitiveArgumentLinear_apply,
      primitiveClockLinear_apply, Function.comp_def] using hdiverges.comp hφ.tendsto_atTop
  exact retainedAffineMap_primary D E C hdependent hlogs M hM hbound L hdiv

/-- A finite actual call clock gives a bounded ordinary expression with
the same values on all independent inputs.
Source: 11-counting.tex:855–862. -/
theorem retained_call_ordinary_clock {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ t ∈ C.ordinaryDomain, ‖t‖ ≤ M)
    (P : PrimitiveCall d) (j : Fin 2) (v : ℝ)
    (hlimit : Tendsto (fun q => P.primitive.model.clock j (P.arguments (input q))) atTop (𝓝 v)) :
    ∃ ordinary : BoundedOrdinaryInput C.ordinaryDomain,
      ∀ x, P.primitive.model.clock j (P.arguments (retainedAffineMap D E C x)) =
        ordinary.value (fun l => x (Fin.castAdd E.freeCount l)) := by
  exact retainedAffineMap_ordinary_clock D E C M hM hbound
    ((primitiveClockLinear P.primitive.model j).comp (primitiveArgumentLinear P)) v hlimit

/-- The actual large-call nonclock tuple is the retained ordinary factor. -/
theorem retained_call_withoutClocks {d : ℕ} {input : ℕ → Space d}
    {D : LinearFlagReduction input} {E : RetainingExtension D.flag}
    {C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit}
    {P : PrimitiveCall d} {room : LargeTerminalCallRoom P input}
    (hargs : CallOrdinaryArguments D E C (.large room) C.ordinaryDomain) :
    ∃ args : Space E.ordinaryCount →L[ℝ] Space P.argumentCount,
      ∀ x, P.primitive.model.withoutClocks (P.arguments (retainedAffineMap D E C x)) =
        args (fun j => x (Fin.castAdd E.freeCount j)) := by
  obtain ⟨args, hidentity, _⟩ := hargs
  exact ⟨args, hidentity⟩

end Hilbert16.RawPackets
