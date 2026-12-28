import Mathlib.Logic.Equiv.Fin.Basic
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
/-! # The independent coordinates after a promotion

Move the selected residual into the last active position and leave
the other exogenous coordinates in their original order. There is
no independent transverse parameter in this case.
Source: `05-elimination.tex:84–98,100–115,233–245,352–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C (e + 1) r} {R : LiftRequest X I L}

private def separateLast {x y : ℕ} (size : x = y + 1) : Fin x ≃ Fin y ⊕ Fin 1 :=
  (finCongr size).trans finSumFinEquiv.symm

private theorem separateLast_low {x y : ℕ} (size : x = y + 1) (j : Fin y) :
    separateLast size (Fin.cast size.symm j.castSucc) = Sum.inl j := by
  subst x
  change separateLast rfl (Fin.castAdd 1 j) = Sum.inl j
  simp [separateLast]

private theorem separateLast_last {x y : ℕ} (size : x = y + 1) :
    separateLast size (Fin.cast size.symm (Fin.last y)) = Sum.inr 0 := by
  subst x
  change separateLast rfl (Fin.natAdd y (0 : Fin 1)) = Sum.inr 0
  simp [separateLast]

private def insertResidual (ξ : Fin (e + 1)) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) :=
  (Equiv.sumComm (Fin 1) (Fin e)).trans
    (finSumFinEquiv.trans ((finSuccEquiv' (Fin.last e)).trans (finSuccEquiv' ξ).symm))

private theorem insertResidual_left (ξ : Fin (e + 1)) :
    insertResidual ξ (Sum.inl 0) = ξ := by
  change (finSuccEquiv' ξ).symm ((finSuccEquiv' (Fin.last e)) (Fin.last e)) = _
  rw [finSuccEquiv'_at, finSuccEquiv'_symm_none]

private theorem insertResidual_right (ξ : Fin (e + 1)) (j : Fin e) :
    insertResidual ξ (Sum.inr j) = ξ.succAbove j := by
  change (finSuccEquiv' ξ).symm ((finSuccEquiv' (Fin.last e)) j.castSucc) = _
  rw [finSuccEquiv'_last_apply_castSucc]
  exact finSuccEquiv'_symm_some _ _

def promotionOrder (zero : R.mode.fresh = 0) (p : CommonInputs D E R.mode.fresh)
    (ξ : Fin (e + 1)) : Fin ((X.n + e) + X.k) ≃ Fin (E.n + E.k) :=
  let split : Fin (X.n + e) ≃ (Fin Y.n ⊕ Fin 1) ⊕ Fin e :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (separateLast R.center.1) (Equiv.refl _))
  let pack := split.trans ((Equiv.sumAssoc _ _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (insertResidual ξ)).trans finSumFinEquiv))
  let size : D.n + D.k = E.n + E.k := by
    have := p.count
    have := p.free
    omega
  finSumFinEquiv.symm.trans ((Equiv.sumCongr pack (finCongr R.center.2.1)).trans
    (finSumFinEquiv.trans (L.perm.trans (finCongr size))))

variable (p : CommonInputs D E R.mode.fresh) (zero : R.mode.fresh = 0)
  (ξ : Fin (e + 1))

theorem promotionOrder_lower (keep : p.retains) (j : Fin Y.n) :
    promotionOrder zero p ξ (Fin.castAdd X.k (Fin.castAdd e (Fin.cast R.center.1.symm j.castSucc))) =
      p.position (L.perm (Fin.castAdd Y.k (Fin.castAdd (e + 1) j))) := by
  apply Fin.ext
  rw [p.position_val keep, zero, Nat.zero_add]
  simp [promotionOrder, separateLast_low]

theorem promotionOrder_parameter (keep : p.retains) :
    promotionOrder zero p ξ (Fin.castAdd X.k (Fin.castAdd e (Fin.cast R.center.1.symm (Fin.last Y.n)))) =
      p.position (L.perm (Fin.castAdd Y.k (Fin.natAdd Y.n ξ))) := by
  apply Fin.ext
  rw [p.position_val keep, zero, Nat.zero_add]
  simp [promotionOrder, separateLast_last, insertResidual_left]

theorem promotionOrder_extra (keep : p.retains) (j : Fin e) :
    promotionOrder zero p ξ (Fin.castAdd X.k (Fin.natAdd X.n j)) =
      p.position (L.perm (Fin.castAdd Y.k (Fin.natAdd Y.n (ξ.succAbove j)))) := by
  apply Fin.ext
  rw [p.position_val keep, zero, Nat.zero_add]
  simp [promotionOrder, insertResidual_right]

theorem promotionOrder_free (keep : p.retains) (j : Fin Y.k) :
    promotionOrder zero p ξ (Fin.natAdd (X.n + e) (Fin.cast R.center.2.1.symm j)) =
      p.position (L.perm (Fin.natAdd (Y.n + (e + 1)) j)) := by
  apply Fin.ext
  rw [p.position_val keep, zero, Nat.zero_add]
  simp [promotionOrder]

#print axioms promotionOrder
#print axioms promotionOrder_lower
#print axioms promotionOrder_parameter
#print axioms promotionOrder_extra
#print axioms promotionOrder_free

end Hilbert16.CleanRoom.LiftRequest
