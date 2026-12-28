import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Selecting the positive equations from the current raw slots -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M K l d q : ℕ} {G : FlagSignature M K} {c : Space l} {r : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G (l+q) (Fin.append c r)}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  (idx : Fin q → Fin (d+1)) (pos : ∀ i, (Y (idx i)).Positive)

include H pos in
/-- The selected system is ready on the same product. The
first slot is the context and no unselected raw is assumed
positive. Source: `04-calculus.tex:197–221,1068–1105`. -/
theorem subsystem_joint_ready : Stage.Ready (Stage.subsystem Y idx) := by
  obtain ⟨laws,initial,compatible,dom⟩ := H.ready
  let j : Fin (q+1) → Fin (d+1) := Fin.cons 0 idx
  have eq : Stage.subsystem Y idx = Y ∘ j := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simp only [Stage.subsystem,j,Function.comp_apply,Fin.cons_succ]
  rw [eq]
  refine ⟨laws.select j,?_,fun i => compatible (j i),fun i => dom (j i)⟩
  intro i
  induction i using Fin.cases with
  | zero => exact initial
  | succ i => simpa only [Function.comp_apply,j,Fin.cons_succ] using pos i

include H pos in
theorem subsystem_ready : Stage.SolverReady (Stage.subsystem Y idx) :=
  (subsystem_joint_ready H idx pos).solver

#print axioms subsystem_joint_ready
#print axioms subsystem_ready

end Hilbert16.CleanRoom.RawStack
