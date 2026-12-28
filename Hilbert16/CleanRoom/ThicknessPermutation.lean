import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The independent coordinates of the lifted thickness layout

Place the transverse parameter first. All center coordinates retain
the order prescribed by the center layout. This includes both the
independent exogenous block and the original free inputs.
Source: `05-elimination.tex:84–98,233–245,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

private def splitLast (X Y : ℕ) (h : X = Y + 1) : Fin X ≃ Fin 1 ⊕ Fin Y :=
  (finCongr h).trans (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))

private theorem splitLast_low {x y : ℕ} (h : x = y + 1) (j : Fin y) :
    splitLast x y h (Fin.cast h.symm j.castSucc) = Sum.inr j := by
  subst x
  change splitLast _ _ rfl (Fin.castAdd 1 j) = Sum.inr j
  simp [splitLast]

private theorem splitLast_last {x y : ℕ} (h : x = y + 1) :
    splitLast x y h (Fin.cast h.symm (Fin.last y)) = Sum.inl 0 := by
  subst x
  change splitLast _ _ rfl (Fin.natAdd y (0 : Fin 1)) = Sum.inl 0
  simp [splitLast]

def thicknessOrder (thick : R.mode.fresh = 1) (p : CommonInputs D E R.mode.fresh) :
    Fin ((X.n + e) + X.k) ≃ Fin (E.n + E.k) :=
  let split : Fin ((X.n + e) + X.k) ≃ ((Fin 1 ⊕ Fin Y.n) ⊕ Fin e) ⊕ Fin Y.k :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (splitLast _ _ R.center.1) (Equiv.refl _)))
      (finCongr R.center.2.1))
  let group : ((Fin 1 ⊕ Fin Y.n) ⊕ Fin e) ⊕ Fin Y.k ≃ Fin 1 ⊕ ((Fin Y.n ⊕ Fin e) ⊕ Fin Y.k) :=
    (Equiv.sumCongr (Equiv.sumAssoc _ _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)
  let center := (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans L.perm)
  let size : 1 + (D.n + D.k) = E.n + E.k := by
    have := p.count
    have := p.free
    omega
  split.trans (group.trans ((Equiv.sumCongr (Equiv.refl _) center).trans
    (finSumFinEquiv.trans (finCongr size))))

variable (p : CommonInputs D E R.mode.fresh) (thick : R.mode.fresh = 1)

theorem thicknessOrder_lower (keep : p.retains) (j : Fin Y.n) :
    thicknessOrder thick p (Fin.castAdd X.k (Fin.castAdd e (Fin.cast R.center.1.symm j.castSucc))) =
      p.position (L.perm (Fin.castAdd Y.k (Fin.castAdd e j))) := by
  apply Fin.ext
  rw [p.position_val keep, thick]
  simp [thicknessOrder, splitLast_low]

theorem thicknessOrder_parameter :
    (thicknessOrder thick p
      (Fin.castAdd X.k (Fin.castAdd e (Fin.cast R.center.1.symm (Fin.last Y.n))))).val = 0 := by
  simp [thicknessOrder, splitLast_last]

theorem thicknessOrder_extra (keep : p.retains) (j : Fin e) :
    thicknessOrder thick p (Fin.castAdd X.k (Fin.natAdd X.n j)) =
      p.position (L.perm (Fin.castAdd Y.k (Fin.natAdd Y.n j))) := by
  apply Fin.ext
  rw [p.position_val keep, thick]
  simp [thicknessOrder]

theorem thicknessOrder_free (keep : p.retains) (j : Fin Y.k) :
    thicknessOrder thick p (Fin.natAdd (X.n + e) (Fin.cast R.center.2.1.symm j)) =
      p.position (L.perm (Fin.natAdd (Y.n + e) j)) := by
  apply Fin.ext
  rw [p.position_val keep, thick]
  simp [thicknessOrder]

#print axioms thicknessOrder
#print axioms thicknessOrder_lower
#print axioms thicknessOrder_parameter
#print axioms thicknessOrder_extra
#print axioms thicknessOrder_free

end Hilbert16.CleanRoom.LiftRequest
