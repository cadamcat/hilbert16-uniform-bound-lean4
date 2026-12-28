import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.PolynomialRealFunction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.RealPolynomialField
/-! # Literal polynomial packets retaining their construction -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers

/- Proof sketch. Construct the mapped polynomial packet directly with
polyOrdinaryPolynomialPacket and expose its realField and recipe together.
Keep that same packet's evaluationMap and restriction. The flag, reference
coverage and common background fields follow polynomial_literal_packet's
restriction argument. Use polynomialRealEval_spec for the realness input.
Source: `04-calculus.tex:245–313`; `11-counting.tex:838–879`. -/
/-- The literal residual and its finite polynomial operation are selected
together, retaining the exact output packet core and data. -/
def literalPolynomialRecipe {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (coordinates : RealFlagCoordinates F n b)
    (context : RealPacketField Tag F n b)
    (context_flag : FieldFlagIdentity context coordinates)
    (leaf : Fin s → LiteralPacketOn coordinates context)
    (p : PacketPolynomial s) (hp : polynomialIsReal p) :
    Σ Q : LiteralPacketOn coordinates context,
      RealPolynomialRecipe context (fun i => (leaf i).field) p Q.field := by
  classical
  let tuple : PacketTuple context.core s := literalPacketTuple leaf
  have input_core : ∀ j, tuple.core j = (leaf j).field.core := fun _ => rfl
  have input_data : ∀ j, HEq (tuple.data j) (leaf j).field.data := fun _ => HEq.rfl
  have hreal : ∀ v : Fin s → ℝ, (p.eval (fun j => (v j : ℂ))).im = 0 := by
    intro v
    rw [polynomialRealEval_spec p hp v]
    exact Complex.ofReal_im _
  let packet := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket tuple
    (fun j => ((leaf j).evalMap).toLoose) p context.data
    (fun j R => ((leaf j).evalMap).controlsSame R) (fun j => ((leaf j).evalMap).growthControlInvariant)
  let operation := PolynomialRealization.mapped packet
  let Qfield : RealPacketField Tag F n b :=
    operation.realField (fun i => (leaf i).field) input_core hreal
  have hflag : FieldFlagIdentity Qfield coordinates := by
    refine ⟨packet.actual.restriction.real_subset.trans context_flag.domain, ?_, ?_, ?_⟩
    · intro x hx
      funext i
      have hxC : x ∈ context.core.realDomain := packet.actual.restriction.real_subset hx
      have hlog := restriction_realLogarithm_eq packet.actual.restriction hx i
      have hctx := congrFun (context_flag.scales x hxC) i
      have hctxscale : context.scale x i =
          Real.exp ((context.core.realLogarithm x hxC i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hxC]
      rw [hctxscale] at hctx
      have hQ : Qfield.scale x i =
          Real.exp ((Qfield.core.realLogarithm x hx i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hx]
      rw [hQ]
      simp only [Qfield, PolynomialRealization.realField, RealPacketField.ofCore]
      rw [hlog]
      exact hctx
    · intro x hx i
      have hxC : x ∈ context.core.realDomain := packet.actual.restriction.real_subset hx
      have hbg := restriction_realBackground_eq packet.actual.restriction hx i
      simp only [Qfield, PolynomialRealization.realField, RealPacketField.ofCore]
      rw [hbg]
      exact context_flag.backgrounds x hxC i
    · obtain ⟨R⟩ := packet_request_exists m n k b
      exact PacketRestriction.reference_covered context_flag packet.actual.restriction R
  let Qlit : LiteralPacketOn coordinates context := {
    field := Qfield
    flag := hflag
    evalMap := packet.evaluationMap
    backgroundAtlas := packet.actual.restriction.backgroundAtlas
    background := packet.actual.restriction.background
    logarithm := packet.actual.restriction.logarithm
    lift := packet.actual.restriction.lift
    free_domain := packet.free_domain
  }
  exact ⟨Qlit, operation.recipe (fun i => (leaf i).field) input_core input_data hreal⟩
/-- The literal polynomial recipe on the given fields. -/
theorem exists_literalPolynomial_recipe {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (coordinates : RealFlagCoordinates F n b)
    (context : RealPacketField Tag F n b)
    (context_flag : FieldFlagIdentity context coordinates)
    (leaf : Fin s → LiteralPacketOn coordinates context)
    (p : PacketPolynomial s) (hp : polynomialIsReal p) :
    Nonempty (Σ Q : LiteralPacketOn coordinates context,
      RealPolynomialRecipe context (fun i => (leaf i).field) p Q.field) :=
  ⟨literalPolynomialRecipe coordinates context context_flag leaf p hp⟩

end Hilbert16.TerminalModels.TerminalRecipe
