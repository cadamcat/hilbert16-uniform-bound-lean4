import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The terminal arrays of a passive refinement -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.FlagSequences Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {T : Type}
  {new : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}

/-- The two clauses of terminal descent determine both arrays on the
refined flag. An exponent either comes from the old flag or has a
nonzero coordinate at an inserted node.
Source: `04-calculus.tex:1107–1117,1121–1135`. -/
theorem Terminal.array_unique
    {old : PacketCore (FlagLift F) F n b}
    {U : Type} {other : PacketCore U S.signature S.ordinaryCount S.flag.ordinaryLimit}
    (first : Terminal S old.toPacketAtlas new.toPacketAtlas)
    (second : Terminal S old.toPacketAtlas other.toPacketAtlas) :
    new.tree.array = other.tree.array := by
  funext sign
  apply Retest.CoefficientArray.ext
  funext ν
  by_cases supported : ∀ j, j ∉ range S.oldNode → exponentCoordinates S.scaleCount ν j = 0
  · obtain ⟨μ, rfl⟩ := raiseExponent_of_supported S.oldNode ν supported
    change (new.tree.array sign).coeff (exponentOfCoordinates S.scaleCount
      (extendScaleCoefficient S.oldNode (exponentCoordinates m μ))) = _
    apply Subtype.ext
    exact (first.1 sign (exponentCoordinates m μ)).trans (second.1 sign (exponentCoordinates m μ)).symm
  · push Not at supported
    obtain ⟨j, newNode, nonzero⟩ := supported
    rw [← exponentOfCoordinates_coordinates S.scaleCount ν,
      first.2 sign _ j newNode nonzero, second.2 sign _ j newNode nonzero]

#print axioms Terminal.array_unique

end Hilbert16.CleanRoom.Refinement
