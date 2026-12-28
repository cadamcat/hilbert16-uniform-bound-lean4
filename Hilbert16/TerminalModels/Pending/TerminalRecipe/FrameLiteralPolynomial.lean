import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FramePolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.PolynomialRealFunction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.RealPolynomialField
/-! # Literal frame polynomials retaining their selected real field -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers

/- Proof sketch. Use exactly framePolynomialRealField leaf p hp poly.
Its restriction gives the flag domain, scales, backgrounds and reference
coverage as in frame_polynomial_literal_field. The five common frame
equalities are the original operation's restriction and free_domain.
Source: 04-calculus.tex:245–354; 11-counting.tex:838–879. -/
/-- Retain the exact real field of the supplied frame operation before
selecting the literal residual packet. -/
theorem exists_frameLiteralPolynomial_recipe {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (coordinates : RealFlagCoordinates F n b)
    (context : RealPacketField Tag F n b)
    (context_flag : FieldFlagIdentity context coordinates)
    (leaf : Fin s → FrameLiteralLeaf coordinates context)
    (p : PacketPolynomial s) (hp : polynomialIsReal p)
    (poly : FramePolynomialPacket (frameLiteralTuple leaf) p) :
    Nonempty {Q : FrameLiteralLeaf coordinates context //
      Q.field = framePolynomialRealField leaf p hp poly} := by
  classical
  let Qfield : RealPacketField Tag F n b :=
    framePolynomialRealField leaf p hp poly
  have hflag : FieldFlagIdentity Qfield coordinates := by
    refine ⟨poly.actual.restriction.real_subset.trans context_flag.domain, ?_, ?_, ?_⟩
    · intro x hx
      funext i
      have hxC : x ∈ context.core.realDomain := poly.actual.restriction.real_subset hx
      have hlog := restriction_realLogarithm_eq poly.actual.restriction hx i
      have hctx := congrFun (context_flag.scales x hxC) i
      have hctxscale : context.scale x i =
          Real.exp ((context.core.realLogarithm x hxC i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hxC]
      rw [hctxscale] at hctx
      have hQ : Qfield.scale x i =
          Real.exp ((Qfield.core.realLogarithm x hx i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hx]
      rw [hQ]
      simp only [Qfield, framePolynomialRealField, PolynomialRealization.realField, RealPacketField.ofCore]
      rw [hlog]
      exact hctx
    · intro x hx i
      have hxC : x ∈ context.core.realDomain := poly.actual.restriction.real_subset hx
      have hbg := restriction_realBackground_eq poly.actual.restriction hx i
      simp only [Qfield, framePolynomialRealField, PolynomialRealization.realField, RealPacketField.ofCore]
      rw [hbg]
      exact context_flag.backgrounds x hxC i
    · obtain ⟨R⟩ := packet_request_exists m n k b
      exact PacketRestriction.reference_covered context_flag poly.actual.restriction R
  let Q : FrameLiteralLeaf coordinates context := {
    field := Qfield
    flag := hflag
    backgroundAtlas := poly.actual.restriction.backgroundAtlas
    background := poly.actual.restriction.background
    logarithm := poly.actual.restriction.logarithm
    lift := poly.actual.restriction.lift
    free_domain := poly.free_domain
  }
  exact ⟨⟨Q, rfl⟩⟩

end Hilbert16.TerminalModels.TerminalRecipe
