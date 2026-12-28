import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedPairedSectionEndpoints
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The retained coordinate embeddings of matched zero sections -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W U J K : Endpoint source}

/-- The retained last ordinary input and all remaining retained
inputs of a matched pair of zero sections have their exact
positions in the ambient charts. -/
theorem matched_section_geometry (p : Retention W U) (q : Retention J K)
    (old : SectionOf W J) (new : SectionOf U K)
    (pass : p.Passive) (ins : p.sameInsertion q) :
    (∀ i : Fin J.n, (p.ordinary (Fin.cast old.1.symm i.castSucc)).val = (q.ordinary i).val) ∧
    (p.ordinary (Fin.cast old.1.symm (Fin.last J.n))).val = K.n ∧
    (∀ j : Fin J.k, (p.free (Fin.cast old.2.1.symm j)).val = (q.free j).val) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [pass.1,ins.2.2.1.1,ins.2.2.2]
    rfl
  · rw [pass.1]
    simp only [Fin.val_cast,Fin.val_last]
    have le : W.n ≤ U.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
    have := old.1
    have := new.1
    omega
  · intro j
    have equal {a b c d : ℕ} (h : a=b) (h' : c=d)
        (f : Fin a ↪o Fin c) (g : Fin b ↪o Fin d) (eq : HEq f g) (j : Fin b) :
        (f (Fin.cast h.symm j)).val = (g j).val := by
      subst b
      subst d
      obtain rfl := eq_of_heq eq
      rfl
    exact equal old.2.1 new.2.1 p.free q.free ins.2.1.symm j

/-- Literal copies of the old source and refined fields have the
same retained ordinary embedding whenever both passive blocks
are prescribed. -/
theorem ordinary_on_literal_copies {X I X' I' : Endpoint source}
    (p : Retention X I) (q : Retention X' I')
    {t s : ℕ → ℕ} {x : ℕ → Space (I.n+I.k)}
    (physical : X.SelectedFields X' t) (ref : I.FieldsAt I' x s)
    (hp : p.Passive) (hq : q.Passive) : HEq q.ordinary p.ordinary := by
  obtain ⟨_,H,rfl,_,_,_⟩ := physical
  obtain ⟨_,H',rfl,_,_,_⟩ := ref
  apply heq_of_eq
  ext i
  exact (hq.1 i).trans (hp.1 i).symm

#print axioms matched_section_geometry
#print axioms ordinary_on_literal_copies

end Hilbert16.CleanRoom.Retention
