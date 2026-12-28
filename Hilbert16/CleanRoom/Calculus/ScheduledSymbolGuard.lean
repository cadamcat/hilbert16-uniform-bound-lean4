import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ScheduledEntryGuard
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledGuardTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolParent
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolReserve
import Hilbert16.CleanRoom.OwningArrays
/-! # The single-join symbol payment from the preparation law

The parent request names the join directly before the depth of the
projection. The preparation keeps that index. There are no earlier
transitions in the new request.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:95–109,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m q n k : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context}

local notation "Request" => PacketRequest m (n + q) k (Fin.append b u)

/-- The two item laws at the actual unknown-coordinate slots. -/
def SymbolPreparationKeeps (symbols : OwningDerivativeSymbols S.context) : Prop :=
  ∀ (j : Fin m) (i : Fin q) (im : Bool) (L R : Request) (left : TailRequest j L) (right : TailRequest j R),
    L.domainUses = [] → R.domainUses = [] → HeldDemandsKept L R → HeldEntryPrefixes L R →
    let s := symbols j (unknownDerivativeSlot n k i im)
    HeldItemsCovered (withSymbolZeros S.context (s.demand L left)) (s.demand R right) ∧
      HeldEntryPrefixes (withSymbolZeros S.context (s.demand L left)) (s.demand R right)

theorem SymbolPreparationKeeps.entry (producer : SymbolPreparationKeeps symbols) :
    SymbolKeepsEntry symbols := by
  intro a U V left right p positive small _ single noU noV norms words covered later
  have input : HeldItemsCovered U V ∧ HeldEntryPrefixes U V := by
    refine held_of_entries ?_ ?_ ?_
    · intro j hj
      rw [single] at hj
      rw [(Finset.mem_filter.mp hj).2]
      exact covered
    · intro j hj z hz
      rw [norms] at hz
      exact (Finset.notMem_empty _ hz).elim
    · intro j hj t mem le
      rw [single] at hj
      have eq := (Finset.mem_filter.mp hj).2
      have deep := later t mem
      have prior : t.band.val ≤ j.val := le
      omega
  have keep : HeldDemandsKept U V := ⟨fun _ => words.symm.subset, input.1, input.2⟩
  obtain ⟨paid, prefixPaid⟩ := producer a.1 a.2.1 a.2.2 U V left right noU noV keep input.2
  let s := symbols a.1 (unknownDerivativeSlot n k a.2.1 a.2.2)
  let j : Fin m := ⟨p - 1, by omega⟩
  have eq : j.val + 1 = p := Nat.sub_add_cancel positive
  have mem : j ∈ (s.demand U left).retainedJoins := by
    rw [(s.demand_loose U left).retainedJoins, single]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩
  exact eq ▸ prefixPaid.atEntry paid j mem

#print axioms SymbolPreparationKeeps.entry

end Hilbert16.CleanRoom.Series
