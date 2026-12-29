import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.CleanRoom.Calculus.FarTails
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedListPolynomial
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ListedNativeRecipe
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptPrimitiveMembers
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeLeavesOnChart
import Hilbert16.CleanRoom.Calculus.CanonicalPositive
/-! # The common initial room of the recorded native recipe

The old scalar and its native operands keep their finite recipe on
the intersection of their admissible real rooms. Both free rooms keep
the tails of the target sequences, so the smaller primitive occurrences
retain the original tables. Source: `03-separation.tex:91–112`,
`04-calculus.tex:46–77,95–127,1107–1144`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.EliminationCharts Hilbert16.LocalElimination
open Joint JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- A recut of a native occurrence keeps the original chart packet
and the original table. -/
theorem _root_.Hilbert16.CleanRoom.Joint.PrimitiveOccurrence.Realizes.recut
    {a : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ} {input : PrimitiveFlagMap model C}
    {ω : List (Fin a)} {w : PrimitiveOccurrence model input ω}
    {Q : PacketCore (FlagLift F) F n b} (realizes : w.Realizes Q)
    {O : Set (Space n)} {W : Set (Space k)} (inside : Inside Q O W)
    (tail : PrimitiveTable.CutFreeTails w.packet.core W) :
    ∃ next : PrimitiveOccurrence model input ω, next.table = w.table ∧ next.Realizes (Hilbert16.CleanRoom.recut Q O W inside) := by
  obtain ⟨valid, array, _, same, uniform⟩ := realizes
  have exactCore := eq_of_heq same
  let cut : Inside (Hilbert16.CleanRoom.recut w.packet.core w.cutOrdinary w.cutFree w.inside) O W := exactCore ▸ inside
  let next : PrimitiveOccurrence model input ω :=
    { w with cutOrdinary := O, cutFree := W, inside := w.inside.of_recut cut }
  have packet : Hilbert16.CleanRoom.recut Q O W inside = Hilbert16.CleanRoom.recut next.packet.core next.cutOrdinary next.cutFree next.inside :=
    (recut_congr exactCore inside).trans (recut_recut_eq w.inside cut)
  exact ⟨next, rfl, valid, array, tail, heq_of_eq packet, uniform⟩

variable {v r : ℕ} {L : PacketCore (FlagLift F) F n b}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}

end Hilbert16.CleanRoom.Refinement
