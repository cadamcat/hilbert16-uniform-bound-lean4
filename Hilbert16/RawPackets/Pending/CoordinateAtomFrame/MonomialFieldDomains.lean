import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FrameMaps.CanonicalMonomialSourcePreparation
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Chart monomial fields retaining their actual preparation domains -/

set_option autoImplicit false

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers

/-- A full-room exponential monomial retains its selected field construction.
Source: 04-calculus.tex:315–354,407–429; 11-counting.tex:872–879.
Proof sketch: choose the current monomial with its canonical Taylor unit and
factor transport and displayed preparation, then use its canonical real field, retaining that same
packet's core, data and path supply. Transfer the chart flag along its
restriction and use the original full-room and scale sidecars.
-/
theorem coordinateMonomialField_map_with_domainPullbacks
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (γ : Space H.scaleCount) :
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
        Q.value x = Real.exp (-(∑ l, γ l * H.coordinates.scale x l))) ∧
      ∃ M : PreparedPacketEvaluationMap X.field.core Q.core,
        PreparedScaleLossTransport M ∧
        Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core M.prepare ∧
        ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
          ∀ c r s, (Q.core.cutoff c).value r = (Q.core.cutoff c).value s) ∧
        ∃ (N : MonomialPacket X.field.core γ)
          (c : Hilbert16.TerminalModels.TerminalRecipe.MonomialFieldConstruction X.field γ N),
          N.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit X.field.core γ ∧
          c.field = Q ∧ HEq M N.evaluationMap ∧
          ∃ (scaleCoeff : Bool → (j : Fin H.scaleCount) → Hilbert16.PacketCalculus.LaterRate j → ComplexOrdinaryGerm H.point)
            (scaleRep : ∀ sign j i, OrdinaryCoefficient H.ordinaryCount H.point (scaleCoeff sign j i)),
            N.core = Hilbert16.ExponentialMonomial.displayedCore H.signature X.field.core γ scaleCoeff scaleRep ∧
            HEq N.evaluationMap
              (Hilbert16.ExponentialMonomial.displayedPreparedEvaluationMap H.signature X.field.core γ scaleCoeff scaleRep) ∧
            M.prepare = Hilbert16.ExponentialMonomial.displayedSourceRequest H.signature X.field.core γ scaleCoeff scaleRep := by
  classical
  obtain ⟨M, hMroom, hTaylor, hMtransport, hMcutoff, hMdomains,
      scaleCoeff, scaleRep, hcore, hmap, hprepare⟩ :=
    Hilbert16.FrameMaps.exists_canonicalMonomialPacket_with_domainPullbacks
      X.field.core X.field.data γ
  let c := Hilbert16.TerminalModels.TerminalRecipe.canonicalMonomialConstruction
    X.field γ M hTaylor
  let Q := c.field
  have hflag : FieldFlagIdentity Q H.coordinates := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      exact X.flag.domain (M.actual.restriction.real_subset hx)
    · intro x hx
      have hxM : x ∈ M.core.realDomain := hx
      have hxX : x ∈ X.field.core.realDomain := M.actual.restriction.real_subset hxM
      funext i
      have hQ : Q.scale x i = Real.exp ((M.core.realLogarithm x hxM i).value.re) := by
        rw [RealPacketField.scale_eq_realScale Q hxM i]
        exact Q.core.realScale_identity x hxM i
      have hX : X.field.scale x i =
          Real.exp ((X.field.core.realLogarithm x hxX i).value.re) := by
        rw [RealPacketField.scale_eq_realScale X.field hxX i]
        exact X.field.core.realScale_identity x hxX i
      rw [hQ, restriction_realLogarithm_eq M.actual.restriction hxM i, ← hX]
      exact congrFun (X.flag.scales x hxX) i
    · intro x hx i
      have hxM : x ∈ M.core.realDomain := hx
      have hxX : x ∈ X.field.core.realDomain := M.actual.restriction.real_subset hxM
      exact (restriction_realBackground_eq M.actual.restriction hxM i).trans
        (X.flag.backgrounds x hxX i)
    · obtain ⟨R⟩ := Hilbert16.RawPacketCovers.packet_request_exists
        H.scaleCount H.ordinaryCount H.freeCount H.point
      exact PacketRestriction.reference_covered X.flag M.actual.restriction R
  have hQval : ∀ x ∈ Q.core.realDomain,
      Q.value x = Real.exp (-(∑ l, γ l * H.coordinates.scale x l)) := by
    intro x hx
    have hvalue := c.value x hx
    simpa only [X.flag.scales x (M.actual.restriction.real_subset hx)] using hvalue
  exact ⟨Q, hflag, M.actual.restriction.backgroundAtlas, M.actual.restriction.background,
    M.actual.restriction.logarithm, M.actual.restriction.lift, M.free_domain, hMroom, hQval,
    ⟨M.evaluationMap, hMtransport, hMdomains, hMcutoff, M, c, hTaylor, rfl,
      HEq.rfl, scaleCoeff, scaleRep, hcore, hmap, hprepare⟩⟩

end Hilbert16.RawPackets
