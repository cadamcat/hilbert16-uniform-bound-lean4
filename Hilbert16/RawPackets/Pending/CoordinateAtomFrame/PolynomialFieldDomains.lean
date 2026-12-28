import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.PolynomialMapPreparationDomains
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.PacketCalculus.Pending.PolynomialScaleLossTransport
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialRoom
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
/-! # Actual real polynomial fields retaining their preparation domains -/

set_option autoImplicit false

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers

/-- Construct the polynomial from the actual leaf maps, then retain its
same core, data, selected paths and evaluation map in its full-room real field.
The leaf certificates supply the final map's domain pullbacks internally.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313;
11-counting.tex:854–871. -/
theorem polynomialFullRoomField_with_domainPullbacks {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {s : ℕ}
    (C : RealFlagCoordinates F n b) (P : RealPacketField Tag F n b)
    (hP : FieldFlagIdentity P C) (leaf : Fin s → LiteralPacketOn C P)
    (p : RealPacketPolynomial s)
    (hleafroom : ∀ i, (leaf i).field.core.realDomain = P.core.realDomain)
    (hleafscale : ∀ i, PreparedScaleLossTransport (leaf i).evalMap)
    (hleafdomains : ∀ i, Hilbert16.FramePolynomial.PreparationDomainPullbacks P.core (leaf i).evalMap.prepare) :
    let poly := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket (literalPacketTuple leaf)
      (fun i => (leaf i).evalMap.toLoose) p.complex P.data
      (fun i R => (leaf i).evalMap.controlsSame R)
      (fun i => (leaf i).evalMap.growthControlInvariant)
    ∃ Q : LiteralPacketOn C P, Q.field.core.realDomain = P.core.realDomain ∧
      PreparedScaleLossTransport Q.evalMap ∧
      (∀ x ∈ Q.field.core.realDomain,
        Q.field.value x = p.eval (fun i => (leaf i).field.value x)) ∧
      Q.field.core = poly.core ∧
      Nonempty (Hilbert16.TerminalModels.TerminalRecipe.RealPolynomialRecipe P
        (fun i => (leaf i).field) p.complex Q.field) ∧
      HEq Q.field.data poly.data ∧ HEq Q.field.path_supply poly.path_supply ∧
      HEq Q.evalMap poly.evaluationMap ∧ Q.evalMap.prepare = poly.evaluationMap.prepare ∧
      Hilbert16.FramePolynomial.PreparationDomainPullbacks P.core Q.evalMap.prepare ∧
      ((∀ c r s, (P.core.cutoff c).value r = (P.core.cutoff c).value s) →
        ∀ c r s, (Q.field.core.cutoff c).value r = (Q.field.core.cutoff c).value s) := by
  let poly := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket (literalPacketTuple leaf)
    (fun i => (leaf i).evalMap.toLoose) p.complex P.data
    (fun i R => (leaf i).evalMap.controlsSame R)
    (fun i => (leaf i).evalMap.growthControlInvariant)
  have hroom : poly.core.realDomain = P.core.realDomain :=
    polyOrdinaryTerminalCore_fullRoom (literalPacketTuple leaf)
      (fun i x hx => by
        change x ∈ (leaf i).field.core.realDomain
        rwa [hleafroom i]) p.complex
  have hscale : PreparedScaleLossTransport poly.evaluationMap :=
    Hilbert16.PacketCalculus.polynomialScaleLossTransport (literalPacketTuple leaf)
      (fun i => (leaf i).evalMap) hleafscale p.complex
  have hdomains : Hilbert16.FramePolynomial.PreparationDomainPullbacks P.core poly.evaluationMap.prepare :=
    Hilbert16.FramePolynomial.preparationDomainPullbacks_polynomialPacket (literalPacketTuple leaf)
      (fun i => (leaf i).evalMap) p.complex P.data hleafdomains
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
  refine ⟨Q, ?_, hscale, ?_, rfl, ⟨{
    tuple := literalPacketTuple leaf
    input_core := fun _ => rfl
    input_data := fun _ => HEq.rfl
    realization := .mapped poly
  }⟩, HEq.rfl, HEq.rfl, HEq.rfl, rfl, hdomains, fun h c r s => h c r s⟩
  · change poly.core.realDomain = P.core.realDomain
    exact hroom
  intro x hx
  change x ∈ poly.core.realDomain at hx
  have hv := RealPacketField.ofCore_value (C := poly.core) (D := poly.data)
    (real := him) hfun_eq hx
  change Qfield.value x = p.eval (fun i => (leaf i).field.value x)
  exact hv.trans
    (RealPacketPolynomial.polynomialRealEval_eq p (fun i => (leaf i).field.value x))


end Hilbert16.RawPackets
