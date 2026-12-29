import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEntry
/-! # The retained symbol law at the actual solved request

The implicit construction uses the derivative slots of the unknown
ordinary coordinates. For those slots the demand is the one of the
retained tail at the zero prefix. Its preparation law suffices for
the entire extension of the old list.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:95–109,141–158,356–402,1010–1075`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Co}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'}

local notation "Request" => PacketRequest m (n + q) k (Fin.append b u)

theorem symbolPreparation_of_retained
    (producer : ∀ (j : Fin m) (i : Fin q) (im : Bool) (L Q : Request)
        (left : PrefixTailRequest j 0 L) (right : PrefixTailRequest j 0 Q),
      L.domainUses = [] → Q.domainUses = [] → HeldDemandsKept L Q → HeldEntryPrefixes L Q →
      let T := retainedOwningTail S.context S.contextData j (unknownDerivativeSlot n k i im)
      HeldItemsCovered (withSymbolZeros S.context (T.demand L left)) (T.demand Q right) ∧
        HeldEntryPrefixes (withSymbolZeros S.context (T.demand L left)) (T.demand Q right)) :
    SymbolPreparationKeeps (contextSymbols S) :=
  fun j i im L Q left right => producer j i im L Q (TailRequest.toPrefix left) (TailRequest.toPrefix right)

end Hilbert16.CleanRoom.Series
