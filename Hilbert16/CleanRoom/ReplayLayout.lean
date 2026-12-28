import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The common coordinates of the physical and exogenous blocks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {V : Segment X I E}

/-- The retained independent inputs in the two layouts are the
same ones used in the chronological argument comparisons. The
new active coordinate is either the inserted thickness parameter
or the promotion residual. Source: `05-elimination.tex:233–245,
334–352,389–399`. -/
def placed (M : Layout V e' r') (remaining : Fin e' ↪ Fin e)
    (consumed : Fin e → Prop) : Prop :=
  ∃ p : CommonInputs D E R.mode.fresh, p.retains ∧
    (∀ i : Fin Y.n,
      p.position (L.perm (Fin.castAdd Y.k (Fin.castAdd e i))) =
        M.perm (Fin.castAdd X.k (Fin.castAdd e' (Fin.cast R.center.1.symm i.castSucc)))) ∧
    (∀ i : Fin Y.k,
      p.position (L.perm (Fin.natAdd (Y.n + e) i)) =
        M.perm (Fin.natAdd (X.n + e') (Fin.cast R.center.2.1.symm i))) ∧
    (∀ i : Fin e',
      p.position (L.perm (Fin.castAdd Y.k (Fin.natAdd Y.n (remaining i)))) =
        M.perm (Fin.castAdd X.k (Fin.natAdd X.n i))) ∧
    let last := M.perm (Fin.castAdd X.k (Fin.castAdd e' (Fin.cast R.center.1.symm (Fin.last Y.n))))
    (R.mode.fresh = 1 → last.val = 0) ∧
    ∀ i, consumed i → p.position (L.perm (Fin.castAdd Y.k (Fin.natAdd Y.n i))) = last

#print axioms placed

end Hilbert16.CleanRoom.LiftRequest
