import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.PolynomialMapSamples
import Hilbert16.LocalElimination.Source.CanonicalMonomialMapSamples
import Hilbert16.LocalElimination.Source.ScaledOrdinaryMapSamples
import Hilbert16.OneRateLayers.Pending.CompactComplexExtension
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.MonomialField
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.OrdinaryField
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialField
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # The coordinate fields with their original local map transports -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.RawPacketCovers Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
open scoped Topology

/-- The ordinary coordinate factor keeps its exact evaluation and sample transport. -/
theorem coordinateOrdinaryField_map_with_samples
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
        PreparedScaleLossTransport M ∧ Nonempty (MapSampleTransport M.toLoose) ∧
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
  obtain ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval, M, hM, samples, hQcutoff, hf₀, hsource⟩ :=
    Hilbert16.FrameMaps.exists_scaledOrdinaryFunction_with_map_samples X.field H.coordinates X.flag
      W hWopen V hVanalytic.differentiableOn f
      (fun t ht => (hVreal t ht).2) hroom
  exact ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval, M, hM, samples, hQcutoff,
    W, V, hWopen, hKW, hVanalytic, hVreal, hroom, hf₀, hsource⟩

/-- The monomial coordinate factor retains its displayed evaluation. -/
theorem coordinateMonomialField_map_with_samples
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
        PreparedScaleLossTransport M ∧ Nonempty (MapSampleTransport M.toLoose) ∧
        ∃ (N : MonomialPacket X.field.core γ)
          (c : Hilbert16.TerminalModels.TerminalRecipe.MonomialFieldConstruction X.field γ N),
          N.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit X.field.core γ ∧
          c.field = Q := by
  classical
  obtain ⟨M, hMroom, hTaylor, hMtransport, samples⟩ :=
    Hilbert16.TerminalModels.TerminalRecipe.exists_monomialPacket_with_samples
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
    ⟨M.evaluationMap, hMtransport, samples, M, c, hTaylor, rfl⟩⟩

/-- The actual polynomial packet supplies the full-room field and its evaluation. -/
theorem polynomialFullRoomField_with_samples {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {s : ℕ}
    (C : RealFlagCoordinates F n b) (P : RealPacketField Tag F n b)
    (hP : FieldFlagIdentity P C) (leaf : Fin s → LiteralPacketOn C P)
    (p : RealPacketPolynomial s) (poly : PolynomialPacket (literalPacketTuple leaf) p.complex)
    (hroom : poly.core.realDomain = P.core.realDomain)
    (hscale : PreparedScaleLossTransport poly.evaluationMap)
    (samples : MapSampleTransport poly.evaluationMap.toLoose) :
    ∃ Q : LiteralPacketOn C P, Q.field.core.realDomain = P.core.realDomain ∧
      PreparedScaleLossTransport Q.evalMap ∧ Nonempty (MapSampleTransport Q.evalMap.toLoose) ∧
      (∀ x ∈ Q.field.core.realDomain,
        Q.field.value x = p.eval (fun i => (leaf i).field.value x)) ∧
      Q.field.core = poly.core ∧
      Nonempty (Hilbert16.TerminalModels.TerminalRecipe.RealPolynomialRecipe P
        (fun i => (leaf i).field) p.complex Q.field) := by
  have hargs : ∀ x (hx : x ∈ poly.core.realDomain),
      (fun i => (((literalPacketTuple leaf).core i).realCentral x
        (poly.actual.input_room i hx)).value) =
        fun i => ((leaf i).field.value x : ℂ) := by
    intro x hx
    funext i
    exact (leaf i).field.actual x (poly.actual.input_room i hx)
  have hfun_eq : ∀ x ∈ poly.core.realDomain,
      poly.core.realFunction x =
        (polynomialRealEval p.complex (fun i => (leaf i).field.value x) : ℂ) := by
    intro x hx
    rw [← poly.core.realFunction_identity x hx, poly.actual.real_identity x hx,
      hargs x hx, polynomialRealEval_spec p.complex (RealPacketPolynomial.isReal p)]
  have him : ∀ x ∈ poly.core.realDomain, (poly.core.realFunction x).im = 0 := by
    intro x hx
    rw [hfun_eq x hx]
    simp
  let Qfield : RealPacketField Tag F n b :=
    RealPacketField.ofCore poly.core poly.data him
  have hflag : FieldFlagIdentity Qfield C := by
    refine ⟨poly.actual.restriction.real_subset.trans hP.domain, ?_, ?_, ?_⟩
    · intro x hx
      funext i
      have hxP : x ∈ P.core.realDomain :=
        poly.actual.restriction.real_subset hx
      have hlog := restriction_realLogarithm_eq poly.actual.restriction hx i
      have hPscale := congrFun (hP.scales x hxP) i
      have hPscale' : P.scale x i =
          Real.exp ((P.core.realLogarithm x hxP i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hxP]
      rw [hPscale'] at hPscale
      have hQscale : Qfield.scale x i =
          Real.exp ((Qfield.core.realLogarithm x hx i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hx]
      rw [hQscale]
      simp only [Qfield, RealPacketField.ofCore]
      rw [hlog]
      exact hPscale
    · intro x hx i
      have hxP : x ∈ P.core.realDomain :=
        poly.actual.restriction.real_subset hx
      have hbg := restriction_realBackground_eq poly.actual.restriction hx i
      simp only [Qfield, RealPacketField.ofCore]
      rw [hbg]
      exact hP.backgrounds x hxP i
    · obtain ⟨R⟩ := packet_request_exists m n k b
      exact PacketRestriction.reference_covered hP poly.actual.restriction R
  let Q : LiteralPacketOn C P := {
    field := Qfield
    flag := hflag
    evalMap := poly.evaluationMap
    backgroundAtlas := poly.actual.restriction.backgroundAtlas
    background := poly.actual.restriction.background
    logarithm := poly.actual.restriction.logarithm
    lift := poly.actual.restriction.lift
    free_domain := poly.free_domain
  }
  refine ⟨Q, ?_, hscale, ⟨samples⟩, ?_, rfl, ⟨{
    tuple := literalPacketTuple leaf
    input_core := fun _ => rfl
    input_data := fun _ => HEq.rfl
    realization := .mapped poly
  }⟩⟩
  · change poly.core.realDomain = P.core.realDomain
    exact hroom
  intro x hx
  change x ∈ poly.core.realDomain at hx
  have hv := RealPacketField.ofCore_value (C := poly.core) (D := poly.data)
    (real := him) hfun_eq hx
  change Qfield.value x = p.eval (fun i => (leaf i).field.value x)
  exact hv.trans
    (RealPacketPolynomial.polynomialRealEval_eq p (fun i => (leaf i).field.value x))

#print axioms coordinateOrdinaryField_map_with_samples
#print axioms coordinateMonomialField_map_with_samples
#print axioms polynomialFullRoomField_with_samples

end Hilbert16.RawPackets
