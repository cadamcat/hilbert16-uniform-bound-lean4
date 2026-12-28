import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExposedAdmission
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.ProductExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredHistory
/-! # The real tests for distributed arithmetic

Between analytic operations the arithmetic can be distributed
without any new analytic test. Each term still sees the same
interior calls in their original domains.
Source: `05-elimination.tex:264–281,283–293,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {m n k d : ℕ} {a : ℕ → Space (n + k)} {b : Space n}
  {base : Fin d → Space (n + k) → ℝ} {scales : Space (n + k) → Space m}
  {f : PacketFormula d n m k}

theorem Admissible.factors (adm : f.Admissible a b base scales) :
    ∀ z ∈ f.factorsInOrder, z.Admissible a b base scales := by
  induction f with
  | add f g hf hg | mul f g hf hg =>
    intro z hz
    exact Or.elim (List.mem_append.mp hz) (hf adm.1 z) (hg adm.2 z)
  | monomial => intro z hz; cases hz
  | _ => intro z hz; rw [List.mem_singleton.mp hz]; exact adm

theorem admissible_product (xs : List (PacketFormula d n m k))
    (valid : ∀ z ∈ xs, z.Admissible a b base scales) :
    (xs.foldr PacketFormula.mul (.const 1)).Admissible a b base scales := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨valid x List.mem_cons_self, ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))⟩

theorem admissible_terms (ts : List (ProductTerm d n m k))
    (valid : ∀ t ∈ ts, ∀ z ∈ t.2, z.Admissible a b base scales) :
    ((ts.map productFormula).foldr PacketFormula.add (.const 0)).Admissible a b base scales := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    exact ⟨⟨trivial, admissible_product _ (valid t List.mem_cons_self)⟩,
      ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))⟩

theorem Admissible.collected (adm : f.Admissible a b base scales) :
    f.collected.Admissible a b base scales :=
  admissible_terms f.products fun t ht z hz => adm.factors z ((f.mem_product_body z).mpr ⟨t, ht, hz⟩)

#print axioms Admissible.collected

end PacketFormula

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (E : Endpoint source)

theorem Endpoint.collected_admissible (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (adm : Stage.wellFormed E.slots E.anchors f) :
    Stage.wellFormed E.slots E.anchors (f.exposed E.instructions).collected :=
  PacketFormula.Admissible.collected (E.exposed_admissible f adm)

theorem Endpoint.collected_value (f : PacketFormula (E.d + 1) E.n E.m E.k) :
    EqOn (E.history.value (f.exposed E.instructions).collected) (E.history.value f)
      E.field.core.realDomain := by
  intro x hx
  exact ((f.exposed E.instructions).eval_collected (fun i => (E.slots i).value) E.field.scale x).trans
    (E.exposed_value f hx)

#print axioms Endpoint.collected_admissible
#print axioms Endpoint.collected_value

end Hilbert16.CleanRoom
