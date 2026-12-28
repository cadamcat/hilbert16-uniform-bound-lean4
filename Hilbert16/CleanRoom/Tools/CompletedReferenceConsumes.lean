import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedReferenceLayout
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The recorded inputs consumed by the replayed promotions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I I' E E' : Endpoint source}
  {B : Segment X I E} {C : Segment X I' E'}

namespace Layout

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The bijection between recorded residuals and the promotions
which consume them is preserved by literal replay. At the promotion
boundary the direct coordinate reading is preserved by the exact
prefix input map, including the independent trial inputs. -/
theorem consumes_replay (L : Layout B e r) (L' : Layout C e r) (old : L.consumes)
    {x : ℕ → Space (I.n+I.k)} {s t : ℕ → ℕ} (ref : I.FieldsAt I' x s)
    (sel : E.SelectedFields E' t) (changes : HEq C.changes B.changes) (records : HEq L'.records L.records)
    (stages : ∀ j < B.changes.length, ∃ (y : ℕ → Space ((B.stage j).n+(B.stage j).k)) (u : ℕ → ℕ),
      (B.stage j).FieldsAt (C.stage j) y u ∧
      ∃ (h : I.Earlier (B.stage j)) (g : I'.Earlier (C.stage j)),
        HEq (I'.inputAt _ g) (I.inputAt _ h)) : L'.consumes := by
  obtain ⟨BI,HI,rfl,_,_,_⟩ := ref
  obtain ⟨BE,HE,rfl,_,_,_⟩ := sel
  have list := eq_of_heq changes
  have recEq := eq_of_heq records
  obtain ⟨indices,hr⟩ := old
  let indices' : Fin r ↪ Fin C.changes.length :=
    { toFun := fun i => Fin.cast (congrArg List.length list.symm) (indices i)
      inj' := fun a b eq => by
        apply indices.injective
        apply Fin.ext
        exact congrArg (fun z : Fin C.changes.length => z.val) eq }
  refine ⟨indices',?_⟩
  intro i
  let j := (indices i).val
  change ∃ (l d : ℕ) (b : Space l) (p : Promotion l I.m I.k)
    (v : Option (PacketFormula d (l+1) I.m I.k))
    (h : HI.endpoint.Earlier (C.stage j)) (ξ : Fin ((C.stage j).n+(C.stage j).k)),
      C.changes[j]? = some (.promotion d b p v) ∧ HEq ξ p.directSlot ∧
      ∀ x ∈ (C.stage j).field.core.realDomain, HI.endpoint.inputAt (C.stage j) h x (L'.records i) = x ξ
  obtain ⟨l,d,b,p,v,h,ξ,read,direct,values⟩ := hr i
  obtain ⟨y,u,fields,oldBefore,newBefore,map⟩ := stages j (indices i).isLt
  have copy {U U' : Endpoint source} {y : ℕ → Space (U.n+U.k)} {u : ℕ → ℕ}
      (same : U.FieldsAt U' y u) (h : I.Earlier U) (g : HI.endpoint.Earlier U')
      (map : HEq (HI.endpoint.inputAt U' g) (I.inputAt U h)) (ξ : Fin (U.n+U.k))
      (values : ∀ x ∈ U.field.core.realDomain, I.inputAt U h x (L.records i) = x ξ) :
      ∃ ξ' : Fin (U'.n+U'.k), HEq ξ' ξ ∧
        ∀ x ∈ U'.field.core.realDomain, HI.endpoint.inputAt U' g x (L'.records i) = x ξ' := by
    obtain ⟨W,H,rfl,_,_,_⟩ := same
    refine ⟨ξ,HEq.rfl,fun x hx => ?_⟩
    rw [eq_of_heq map,recEq]
    exact values x hx
  obtain ⟨ξ',same,read'⟩ := copy fields oldBefore newBefore map ξ values
  exact ⟨l,d,b,p,v,newBefore,ξ',by rw [list]; exact read,same.trans direct,read'⟩

#print axioms consumes_replay

end Layout
end Hilbert16.CleanRoom
