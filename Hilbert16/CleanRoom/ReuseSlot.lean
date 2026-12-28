import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.LocalElimination.TestLaws
/-! # Formula closure for an earlier slot of the same chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

theorem recut_law_same (C : PacketCore Tag G N c) (law : ComplexDatumLaw C)
    (U : Set (Space N)) (W : Set (Space K)) (h : Inside C U W)
    (ord : U = C.ordinaryDomain) (free : W = C.freeDomain) :
    ComplexDatumLaw (recut C U W h) := by
  subst U W
  rw [recut_self]
  exact law

namespace StageHistory

variable (H : StageHistory source Y B)

include H

theorem ordinary_domain (i : Fin (d + 1)) :
    (Y i).core.ordinaryDomain = (Y 0).core.ordinaryDomain := by
  let w := packetFreeInput (B.point 0)
  have old : w ∈ (Y 0).core.freeDomain :=
    (((Y 0).core.real_domain_product _).mp (B.admissible 0)).2
  have iff (j) (y : Space N) :
      Fin.append y w ∈ (Y j).core.realDomain ↔ y ∈ (Y j).core.ordinaryDomain := by
    rw [(Y j).core.real_domain_product]
    simp only [Fin.append_left, Fin.append_right, Stage.free_eq H.ready.solver j, old, and_true]
  ext y
  rw [← iff i, ← iff 0, H.slot_domain]

/-- Every intervening storage operation has carried all older
slots to the same product. Inserting a copy requires no new
analytic restriction. Source: `04-calculus.tex:223–241`. -/
theorem canStore_base (i : Fin (d + 1)) :
    Stage.canStore Y B (.base i) (show (H.packet (.base i)).isSome from rfl) :=
  JointGrowth.ordinary_store (H.packet_result (.base i) rfl)

/-- This case of closure reads the stored scalar and obtains the
ordinary limit on the datum computed for the history.
Source: `04-calculus.tex:197–205,223–241,561–586`. -/
theorem formed_base (i : Fin (d + 1)) : H.Formed (.base i) :=
  ⟨rfl,H.packet_result (.base i) (R := Y i) rfl,fun _ => ⟨H.canStore_base i,H.ordinary_limit i⟩⟩

#print axioms recut_self
#print axioms formed_base

end StageHistory
end Hilbert16.CleanRoom
