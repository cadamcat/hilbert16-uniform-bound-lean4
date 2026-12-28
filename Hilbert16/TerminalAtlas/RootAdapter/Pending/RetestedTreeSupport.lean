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
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedTerminalSupport
/-! # Exact transport of the complete raw tree support

The formal array support and the presentation monoid both transport by
insertion. Hence the union used for the raw tree's children transports
exactly, including exponents whose formal coefficients vanish.
Source: `03-separation.tex:62–76`, `04-calculus.tex:1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {Tag T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)}
  {old : PacketAtlas Tag F n b} {new : PacketAtlas T S.signature S.ordinaryCount S.flag.ordinaryLimit}

/-- The nonzero array terms plus the presentation support are the image
of the corresponding old terms. -/
theorem Terminal.tree_support_image (terminal : Terminal S old new)
    (base : ordinary S S.flag.ordinaryLimit = b) (sign : Bool)
    (oldSupport : Set (Retest.FlagExponent m)) (newSupport : Set (Retest.FlagExponent S.scaleCount))
    (presentation : raiseExponent S.oldNode '' oldSupport = newSupport) :
    extendScaleCoefficient S.oldNode '' {ν : Space m |
      exponentOfCoordinates m ν ∈ Function.support (old.tree.array sign).coeff ∪ oldSupport} =
      {ν' : Space S.scaleCount | exponentOfCoordinates S.scaleCount ν' ∈
        Function.support (new.tree.array sign).coeff ∪ newSupport} := by
  have complete : raiseExponent S.oldNode '' (Function.support (old.tree.array sign).coeff ∪ oldSupport) =
      Function.support (new.tree.array sign).coeff ∪ newSupport := by
    rw [Set.image_union, terminal.support_image base sign, presentation]
  ext γ
  constructor
  · rintro ⟨ν, member, rfl⟩
    have transported : raiseExponent S.oldNode (exponentOfCoordinates m ν) ∈
        Function.support (new.tree.array sign).coeff ∪ newSupport := by
      rw [← complete]
      exact ⟨_, member, rfl⟩
    simpa only [Set.mem_setOf_eq, raiseExponent, exponentCoordinates_ofCoordinates] using transported
  · intro member
    have transported : exponentOfCoordinates S.scaleCount γ ∈
        raiseExponent S.oldNode '' (Function.support (old.tree.array sign).coeff ∪ oldSupport) := by
      rw [complete]
      exact member
    obtain ⟨ν, inside, same⟩ := transported
    refine ⟨exponentCoordinates m ν, ?_, ?_⟩
    · simpa only [Set.mem_setOf_eq, exponentOfCoordinates_coordinates] using inside
    · have eq := congrArg (exponentCoordinates S.scaleCount) same
      simpa only [raiseExponent, exponentCoordinates_ofCoordinates] using eq

#print axioms Terminal.tree_support_image
end Hilbert16.CleanRoom.Refinement
