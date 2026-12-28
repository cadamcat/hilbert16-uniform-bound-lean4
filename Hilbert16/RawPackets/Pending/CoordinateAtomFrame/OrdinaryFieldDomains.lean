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
import Hilbert16.FrameMaps.OrdinaryFunctionDomainPreparation
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.OneRateLayers.Pending.CompactComplexExtension
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Ordinary chart fields with their actual preparation domain certificates

Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,623–652.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers

/-- Fix a holomorphic extension on the closed ordinary chart ball, then
construct its whole-room field and actual evaluation map together with the
map's preparation domain certificate. The same field retains the original
source capabilities, values, chart identities and cutoff invariance.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,623–652. -/
theorem coordinateOrdinaryField_map_with_domainPullbacks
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
        Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core M.prepare ∧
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
  obtain ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval, M, hM, hMdomains, hQcutoff, hf₀, hsource⟩ :=
    Hilbert16.FrameMaps.exists_scaledOrdinaryFunction_with_domainPullbacks X.field H.coordinates X.flag
      W hWopen V hVanalytic.differentiableOn f
      (fun t ht => (hVreal t ht).2) hroom
  exact ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval, M, hM, hMdomains, hQcutoff,
    W, V, hWopen, hKW, hVanalytic, hVreal, hroom, hf₀, hsource⟩


end Hilbert16.RawPackets
