import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StructuralList
/-! # Independent trial coordinates of a square equation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n q d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (E : Endpoint source)

def equations (idx : Fin q → Fin (d+1)) (h : d = E.d) (x : Space (E.n + E.k)) : Space q :=
  fun i => (E.slots (Fin.cast (congrArg Nat.succ h) (idx i))).value x

def axis (h : E.n = l + q) (i : Fin q) : Fin (E.n + E.k) :=
  Fin.castAdd E.k (Fin.cast h.symm (Fin.natAdd l i))

def trialValues (h : E.n = l + q) (x : Space (E.n + E.k)) : Space q :=
  x ∘ E.axis h

/-- All components of the last unknown block vary simultaneously.
The free coordinates and every earlier ordinary input remain fixed.
Source: `04-calculus.tex:210–221`, `05-elimination.tex:319–328,528–567`. -/
def trialPoint (_h : E.n = l + q) (x : Space (E.n + E.k)) (v : Space q) :
    Space (E.n + E.k) :=
  fun i => if a : l ≤ i.val ∧ i.val < l+q then v ⟨i.val-l,by omega⟩ else x i

theorem trial_at_axis (h : E.n = l+q) (x : Space (E.n + E.k)) (v : Space q) (j : Fin q) :
    E.trialPoint h x v (E.axis h j) = v j := by
  have eq : (E.axis h j).val = l + j.val := rfl
  unfold trialPoint
  split
  · congr 1
    exact Fin.ext (by simp [eq])
  · omega

theorem trial_free (h : E.n = l+q) (x : Space (E.n + E.k)) (v : Space q) (j : Fin E.k) :
    E.trialPoint h x v (Fin.natAdd E.n j) = x (Fin.natAdd E.n j) := by
  unfold trialPoint
  rw [dite_eq_right]
  simp [h]

#print axioms trial_at_axis
#print axioms trial_free

end Hilbert16.CleanRoom.Endpoint
