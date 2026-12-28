import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.FrameMaps.Pending.ScaledOrdinaryFunction
import Hilbert16.OneRateLayers.Pending.CompactComplexExtension
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Ordinary analytic fields on a fixed chart frame -/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers

/-- An ordinary analytic function on the chart has a field on the context's whole room,
retaining the chosen complex extension and its source construction on that same field.
Source: 04-calculus.tex:95–158,623–652.
Proof sketch: apply `exists_complexExtension_near_compact` to the closed ordinary ball
of `X.extension`, using `ball_inside`. Apply `FrameMaps.exists_scaledOrdinaryFunction_with_source`
to that extension and `X.flag`; the ordinary part of a context real point lies in the
ball by `real_domain_product` and `X.ordinaryDomain_frame`.
-/
theorem coordinateOrdinaryField_map_with_source
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (f : Space H.ordinaryCount → ℝ)
    (hf : AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain) :
    ∃ Q : RealPacketField (Hilbert16.OneRateLayers.FlagLift H.signature)
        H.signature H.ordinaryCount H.point,
      FieldFlagIdentity Q H.coordinates ∧
      Q.core.backgroundAtlas = X.field.core.backgroundAtlas ∧
      Q.core.background = X.field.core.background ∧
      Q.core.logarithm = X.field.core.logarithm ∧
      Q.core.realLift = X.field.core.realLift ∧
      Q.core.freeDomain = X.field.core.freeDomain ∧
      Q.core.realDomain = X.field.core.realDomain ∧
      (∀ x ∈ Q.core.realDomain,
        Q.value x = f (fun j => x (Fin.castAdd H.freeCount j))) ∧
      ∃ M : PreparedPacketEvaluationMap X.field.core Q.core,
        PreparedScaleLossTransport M ∧
        ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
          ∀ c r s, (Q.core.cutoff c).value r = (Q.core.cutoff c).value s) ∧
        ∃ (U : Set (ComplexSpace H.ordinaryCount))
          (V : ComplexSpace H.ordinaryCount → ℂ), IsOpen U ∧
          (∀ t ∈ Metric.closedBall H.point X.extension.radius,
            (fun j => (t j : ℂ)) ∈ U) ∧
          AnalyticOnNhd ℂ V U ∧
          (∀ t : Space H.ordinaryCount, (fun j => (t j : ℂ)) ∈ U →
            t ∈ H.coordinates.ordinaryDomain ∧
              V (fun j => (t j : ℂ)) = (f t : ℂ)) ∧
          (∀ x ∈ X.field.core.realDomain,
            (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ U) ∧
          ∃ hf₀ : AnalyticAt ℝ f H.point,
            OrdinaryFunctionSourceConstruction X.field U V f hf₀ Q := by
  classical
  obtain ⟨W, V, hWopen, hKW, hVanalytic, hVreal⟩ :=
    Hilbert16.OneRateLayers.exists_complexExtension_near_compact
      H.coordinates.ordinary_open hf (isCompact_closedBall H.point X.extension.radius)
      X.extension.ball_inside
  have hroom : ∀ x ∈ X.field.core.realDomain,
      (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ W := by
    intro x hx
    have hxord := ((X.field.core.real_domain_product x).mp hx).1
    rw [X.ordinaryDomain_frame] at hxord
    exact hKW _ (Metric.ball_subset_closedBall hxord)
  obtain ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval, M, hM, hQcutoff, hf₀, hsource⟩ :=
    Hilbert16.FrameMaps.exists_scaledOrdinaryFunction_with_source X.field H.coordinates X.flag
      W hWopen V hVanalytic.differentiableOn f
      (fun t ht => (hVreal t ht).2) hroom
  exact ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval, M, hM, hQcutoff,
    W, V, hWopen, hKW, hVanalytic, hVreal, hroom, hf₀, hsource⟩

/-- The ordinary analytic field on the whole context room, with its evaluation map.
Source: 04-calculus.tex:95–158,623–652. -/
theorem coordinateOrdinaryField_map
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (f : Space H.ordinaryCount → ℝ)
    (hf : AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain) :
    ∃ Q : RealPacketField (Hilbert16.OneRateLayers.FlagLift H.signature)
        H.signature H.ordinaryCount H.point,
      FieldFlagIdentity Q H.coordinates ∧
      Q.core.backgroundAtlas = X.field.core.backgroundAtlas ∧
      Q.core.background = X.field.core.background ∧
      Q.core.logarithm = X.field.core.logarithm ∧
      Q.core.realLift = X.field.core.realLift ∧
      Q.core.freeDomain = X.field.core.freeDomain ∧
      Q.core.realDomain = X.field.core.realDomain ∧
      (∀ x ∈ Q.core.realDomain,
        Q.value x = f (fun j => x (Fin.castAdd H.freeCount j))) ∧
      ∃ M : PreparedPacketEvaluationMap X.field.core Q.core,
        PreparedScaleLossTransport M ∧
        ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
          ∀ c r s, (Q.core.cutoff c).value r = (Q.core.cutoff c).value s) := by
  obtain ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval,
      M, hM, hQcutoff, _, _, _, _, _, _, _, _, _⟩ :=
    coordinateOrdinaryField_map_with_source H X f hf
  exact ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval, M, hM, hQcutoff⟩

/-- The full-room field on a primitive chart-frame context.
Source: 04-calculus.tex:95–158,315–354,623–652. -/
theorem coordinateOrdinaryField
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicFrameContext H)
    (f : Space H.ordinaryCount → ℝ)
    (hf : AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain) :
    ∃ Q : RealPacketField (Hilbert16.OneRateLayers.FlagLift H.signature)
        H.signature H.ordinaryCount H.point,
      FieldFlagIdentity Q H.coordinates ∧
      Q.core.backgroundAtlas = X.field.core.backgroundAtlas ∧
      Q.core.background = X.field.core.background ∧
      Q.core.logarithm = X.field.core.logarithm ∧
      Q.core.realLift = X.field.core.realLift ∧
      Q.core.freeDomain = X.field.core.freeDomain ∧
      Q.core.realDomain = X.field.core.realDomain ∧
      (∀ x ∈ Q.core.realDomain,
        Q.value x = f (fun j => x (Fin.castAdd H.freeCount j))) ∧
      ∃ M : PreparedPacketEvaluationMap X.field.core Q.core,
        PreparedScaleLossTransport M ∧
        ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
          ∀ c r s, (Q.core.cutoff c).value r = (Q.core.cutoff c).value s) := by
  exact coordinateOrdinaryField_map H X.toMapContext f hf

end Hilbert16.RawPackets
