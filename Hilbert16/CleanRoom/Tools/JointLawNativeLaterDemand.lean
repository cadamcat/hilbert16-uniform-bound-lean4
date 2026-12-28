import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.PacketCalculus.ArithmeticCore
/-! # A later request inherited by the selected native history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R U W : PacketRequest m n k b}

/-- Include the native state's own finite data before using its
continuation, while requesting the new output's ordinary range and
later finite controls.
Source: 03-separation.tex:91–112,191–205,1107–1115,1211–1287;
04-calculus.tex:34–77,494–537. -/
def nativeLaterDemand (W R : PacketRequest m n k b) : PacketRequest m n k b :=
  appendFiniteDemand W [R]

theorem nativeLaterDemand_pays (W R : PacketRequest m n k b) :
    PaysFiniteRequest W (nativeLaterDemand W R) ∧ PaysFiniteRequest R (nativeLaterDemand W R) := by
  obtain ⟨old, requests⟩ := appendFiniteDemand_pays W [R]
  exact ⟨old, requests R (List.mem_singleton.mpr rfl)⟩

/-- At each join already retained in the output, the native state may
keep extra transition entries and a tighter ceiling. Including its
finite data keeps exactly those native entries and that ceiling at
the old joins.
Source: 03-separation.tex:191–205,1107–1115,1211–1287;
04-calculus.tex:34–77,494–537. -/
theorem nativeLaterDemand_extension (native : U.Refines W) (joins : W.retainedJoins = U.retainedJoins)
    (later : LaterRequestExtension U R) :
    LaterRequestExtension W (nativeLaterDemand W R) ∧
      (nativeLaterDemand W R).retainedJoins = R.retainedJoins := by
  have inherit := (nativeLaterDemand_pays W R).1
  refine ⟨⟨inherit.refines, ?_, inherit.buffers, inherit.safe, inherit.collar, ?_, ?_⟩, ?_⟩
  · intro j held
    change W.maximumJoinEpsilon j ≤ min (R.maximumJoinEpsilon j) (W.maximumJoinEpsilon j)
    exact le_min ((native.2.2.2.2.2.1 j).trans (later.2.1 j (joins ▸ held))) le_rfl
  · intro r hr fresh j held l before
    change r ∈ R.normalizations ∪ W.normalizations at hr
    exact later.2.2.2.2.2.1 r ((Finset.mem_union.mp hr).resolve_right fresh)
      (fun old => fresh (native.2.2.2.2.2.2.2.1 old)) j (joins ▸ held) l before
  · intro tr included held
    change tr ∈ R.transitions ++ W.transitions at included
    exact (List.mem_append.mp included).elim
      (fun added => native.2.2.2.2.2.2.1 tr (later.2.2.2.2.2.2 tr added (joins ▸ held))) id
  · change R.retainedJoins ∪ W.retainedJoins = R.retainedJoins
    rw [joins]
    exact Finset.union_eq_left.mpr later.1.2.1

#print axioms nativeLaterDemand_pays
#print axioms nativeLaterDemand_extension
end Hilbert16.CleanRoom.JointGrowth
