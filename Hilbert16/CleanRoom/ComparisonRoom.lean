import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixHitRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
/-! # The common center room at each replay step

The final center layout gives cut balls at the actual inputs of every
earlier stage. Projection of the retained slice fixes exactly the
required free inputs in that chart, including after a domain cut.
Source: `05-elimination.tex:233–245,383–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order pw l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {time : ℕ → ℕ} {powers : Powers}
  {accuracy : Option ℕ}

theorem projected_room (hits : C.Hits)
    (bounds : L.Bounds (ρ ∘ R.referenceIndex) order powers accuracy)
    (unit : ∀ᶠ i in atTop, 0 < ρ (R.referenceIndex i) ∧ ρ (R.referenceIndex i) ≤ 1)
    (large : powers.availableSource ≤ pw)
    (retain : V.retention = R.retention)
    (ht : Tendsto time atTop atTop)
    (clock : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    (p : CommonInputs U E l) (after : U.Earlier D)
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) =
      U.inputAt D after (D.anchors.point (time i))) :
    RoomIn E.anchors.point (V.hitScale ρ) pw (frozenSlice V.oldFree E.anchors.point)
      (select p.ordinary (Fin.cast p.free.symm) ⁻¹' U.field.core.realDomain) := by
  let free (j : Fin X.k) := Fin.cast p.free (V.oldFree j)
  have old (j : Fin Y.k) : ∃ i, (free i).val = (C.oldFree j).val := by
    refine ⟨Fin.cast R.center.2.1.symm j, ?_⟩
    simp only [free, Fin.val_cast, Segment.oldFree, retain]
    exact R.free_inputs j
  have room := L.transported_room hits bounds unit after free old large
  have clockEq : V.hitScale ρ = (ρ ∘ R.referenceIndex) ∘ time :=
    funext fun i => congrArg ρ (clock i)
  rw [clockEq, ← show p.project = ⇑(select p.ordinary (Fin.cast p.free.symm))
    from funext p.project_eq_select]
  refine p.roomIn_project time ht room aligned ?_ (unit.mono fun _ h => ⟨h.1.le, h.2⟩)
  filter_upwards [aligned] with i hi x hx
  exact p.project_frozenSlice V.oldFree free (fun _ => rfl) (a' := U.inputAt D after ∘ D.anchors.point)
    (i' := time i) hi hx

#print axioms projected_room

end Hilbert16.CleanRoom.LiftRequest
