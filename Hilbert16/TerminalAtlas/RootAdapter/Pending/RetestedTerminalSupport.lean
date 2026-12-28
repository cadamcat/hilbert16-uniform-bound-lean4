import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact support of the retained terminal coefficients

The ordinary projection reflects zero coefficient germs. Thus a
retained terminal exponent has a nonzero coefficient precisely when
its source exponent does, in each lateral sign.
Source: `04-calculus.tex:1107–1137`, `11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts Hilbert16.FlagSequences
open scoped Topology

variable {Tag T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)}
  {old : PacketAtlas Tag F n b} {new : PacketAtlas T S.signature S.ordinaryCount S.flag.ordinaryLimit}

/-- The actual terminal arrays have the same support at each retained
exponent. The source ordinary germ can be recovered on the slice where
all additional ordinary coordinates have their base values. -/
theorem Terminal.support_iff_at_retained (terminal : Terminal S old new)
    (base : ordinary S S.flag.ordinaryLimit = b) (sign : Bool) (ν : Space m) :
    exponentOfCoordinates S.scaleCount (extendScaleCoefficient S.oldNode ν) ∈
        Function.support (new.tree.array sign).coeff ↔
      exponentOfCoordinates m ν ∈ Function.support (old.tree.array sign).coeff := by
  let c := (old.tree.array sign).coeff (exponentOfCoordinates m ν)
  let c' := (new.tree.array sign).coeff (exponentOfCoordinates S.scaleCount (extendScaleCoefficient S.oldNode ν))
  change c' ≠ 0 ↔ c ≠ 0
  have pulled : c'.val = ((Quotient.out c.val ∘ ordinary S) : Germ (𝓝 S.flag.ordinaryLimit) ℂ) :=
    terminal.1 sign ν
  have zero : c'.val = 0 ↔ c.val = 0 := by
    rw [pulled]
    exact selector_germ_zero_iff S.retainedOrdinary (congrFun base) c.val
  exact not_congr ⟨fun h => Subtype.ext (zero.mp (congrArg Subtype.val h)),
    fun h => Subtype.ext (zero.mpr (congrArg Subtype.val h))⟩

/-- Every fine terminal exponent in the support has a source exponent,
and the retained terminal germ preserves whether that coefficient is zero. -/
theorem Terminal.support_image (terminal : Terminal S old new)
    (base : ordinary S S.flag.ordinaryLimit = b) (sign : Bool) :
    raiseExponent S.oldNode '' Function.support (old.tree.array sign).coeff =
      Function.support (new.tree.array sign).coeff := by
  ext e
  constructor
  · rintro ⟨μ, active, rfl⟩
    apply (terminal.support_iff_at_retained base sign (exponentCoordinates m μ)).mpr
    simpa only [exponentOfCoordinates_coordinates] using active
  · intro active
    have supported (j : Fin S.scaleCount) (inserted : j ∉ range S.oldNode) :
        exponentCoordinates S.scaleCount e j = 0 := by
      by_contra nonzero
      have vanishes := terminal.2 sign (exponentCoordinates S.scaleCount e) j inserted nonzero
      rw [exponentOfCoordinates_coordinates] at vanishes
      exact active vanishes
    obtain ⟨μ, rfl⟩ := raiseExponent_of_supported S.oldNode e supported
    refine ⟨μ, ?_, rfl⟩
    have before := (terminal.support_iff_at_retained base sign (exponentCoordinates m μ)).mp active
    simpa only [exponentOfCoordinates_coordinates] using before

#print axioms Terminal.support_iff_at_retained
#print axioms Terminal.support_image

end Hilbert16.CleanRoom.Refinement
