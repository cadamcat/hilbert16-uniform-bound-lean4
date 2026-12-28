import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Room
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OrdinaryPacketPackages.Affine.Core
/-! # Lists retained by a finite packet calculation -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.OrdinaryPacketPackages JointGrowth.LaterWordsDraft

/-- A packet calculation specifies which lists of occurrences it retains.
Each retained occurrence has a complex datum. Selection, restriction to a
product with a regime and a change of ordinary coordinates preserve the lists.
Source: `04-calculus.tex:95–127,184–241,623–652,1107–1137`. -/
class ScheduledRecords where
  retains : ∀ {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n},
    PacketCore Tag F n b → (Fin s → PacketCore Tag F n b) → Prop
  complex : ∀ {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {X : Fin s → PacketCore Tag F n b},
    retains C X → ∀ i, ComplexDatumLaw (X i)
  select : ∀ {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {X : Fin s → PacketCore Tag F n b},
    retains C X → ∀ index : Fin t → Fin s, retains C (X ∘ index)
  recut_all : ∀ {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {X : Fin s → PacketCore Tag F n b}, retains C X →
    ∀ {U : Set (Space n)} {W : Set (Space k)} (context : Inside C U W) (inside : ∀ i, Inside (X i) U W),
      W.Nonempty → PacketRegimeWitness (recut C U W context) →
        retains (recut C U W context) (fun i => recut (X i) U W (inside i))
  affine : ∀ {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b c : Space n}
    {C : PacketCore Tag F n b} {X : Fin s → PacketCore Tag F n b} (L : Space n ≃L[ℝ] Space n),
    retains C X → retains (affineCore b c L C) (fun i => affineCore b c L (X i))

namespace JointGrowth.LaterWordsDraft

variable [ScheduledRecords] {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b c : Space n}
  {C : PacketCore Tag F n b} {X : Fin s → PacketCore Tag F n b}

/-- These occurrences belong to a list retained by the chosen calculation. -/
def ScheduledPreparedRecorded (C : PacketCore Tag F n b) (X : Fin s → PacketCore Tag F n b) : Prop :=
  ScheduledRecords.retains C X

theorem ScheduledPreparedRecorded.select (h : ScheduledPreparedRecorded C X) (index : Fin t → Fin s) :
    ScheduledPreparedRecorded C (X ∘ index) := ScheduledRecords.select h index

theorem ScheduledPreparedRecorded.recut_all (h : ScheduledPreparedRecorded C X)
    {ordinary : Set (Space n)} {free : Set (Space k)} (context : Inside C ordinary free)
    (inside : ∀ i, Inside (X i) ordinary free) (nonempty : free.Nonempty)
    (regime : PacketRegimeWitness (recut C ordinary free context)) :
    ScheduledPreparedRecorded (recut C ordinary free context) (fun i => recut (X i) ordinary free (inside i)) :=
  ScheduledRecords.recut_all h context inside nonempty regime

theorem ScheduledPreparedRecorded.affine (L : Space n ≃L[ℝ] Space n) (record : ScheduledPreparedRecorded C X) :
    ScheduledPreparedRecorded (affineCore b c L C) (fun i => affineCore b c L (X i)) :=
  ScheduledRecords.affine L record

#print axioms ScheduledPreparedRecorded.select
#print axioms ScheduledPreparedRecorded.recut_all
#print axioms ScheduledPreparedRecorded.affine

end JointGrowth.LaterWordsDraft
end Hilbert16.CleanRoom
