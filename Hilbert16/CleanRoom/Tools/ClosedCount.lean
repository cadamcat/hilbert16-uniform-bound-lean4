import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
/-! # Names of a closed start without quiet stores

Paired operations store the same number of names, and a quiet operation which
writes no name stores none. Hence a closed start of either strength without
quiet stores keeps the number of names.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,264–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem scalarStores_of_none {i : Instruction} (h : i.writesSlot = none) : i.scalarStores = 0 := by
  cases i <;> simp_all [Instruction.writesSlot, Instruction.scalarStores]

/-- A closed pairing whose quiet operations write no name pairs lists with the
same number of stored names. -/
theorem ClosedPairs.scalarStores_eq {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p s front last xs ys strict →
    (∀ y ∈ ys, p.quietWithNames y.instruction → y.instruction.writesSlot = none) →
    Position.scalarStores xs = Position.scalarStores ys
  | _, _, .nil, _ => rfl
  | _, _, .pair (x := x) (y := y) _ _ _ _ _ _ st _ rest, hq => by
    have tail := ClosedPairs.scalarStores_eq rest fun z hz q => hq z (List.mem_cons_of_mem _ hz) q
    simp only [Position.scalarStores, List.map_cons, List.sum_cons] at tail ⊢
    rw [Retention.step.scalarStores _ st.2.2.1, tail]
  | _, _, .quiet (y := y) e _ rest, hq => by
    have tail := ClosedPairs.scalarStores_eq rest fun z hz q => hq z (List.mem_cons_of_mem _ hz) q
    have none := hq y List.mem_cons_self e
    simp only [Position.scalarStores, List.map_cons, List.sum_cons] at tail ⊢
    rw [scalarStores_of_none none, zero_add, tail]
  | _, _, .frontAdjust (y := y) c rest, hq => by
    have tail := ClosedPairs.scalarStores_eq rest fun z hz q => hq z (List.mem_cons_of_mem _ hz) q
    have none : y.instruction.writesSlot = none := by rw [c]; rfl
    simp only [Position.scalarStores, List.map_cons, List.sum_cons] at tail ⊢
    rw [scalarStores_of_none none, zero_add, tail]

/-- A closed start of either strength without quiet stores keeps the number of
names. Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:264–281`. -/
theorem Closed.count {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.Closed s strict) (quiet : p.NoQuietStores) : X.d = D.d := by
  cases h with
  | unchanged _ => rfl
  | stage _ pairs =>
    rw [← X.scalarStores, ← D.scalarStores]
    exact pairs.scalarStores_eq quiet

#print axioms ClosedPairs.scalarStores_eq
#print axioms Closed.count

end Hilbert16.CleanRoom.Retention
