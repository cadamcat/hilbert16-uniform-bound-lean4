import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Through
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The normalization step on the actual retained chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace StageHistory

variable (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) n m k) (adm : Stage.wellFormed Y B f)
  (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
  (stored : Stage.canStore Y B f ok)

theorem appended_value :
    ((H.absorb f adm ok pos stored).endpoint.slots (Fin.last (d + 1))).value =
      ((H.packet f).get ok).value := by
  have eq : Stage.stored Y B f ok (Fin.last (d + 1)) = (H.packet f).get ok :=
    Fin.snoc_last (α := fun _ => RealPacketField Tag F n b) _ _
  exact congrArg (fun Z => Z.value) eq

theorem appended_array :
    ((H.absorb f adm ok pos stored).endpoint.slots (Fin.last (d + 1))).core.tree.array =
      ((H.packet f).get ok).core.tree.array := by
  have eq : Stage.stored Y B f ok (Fin.last (d + 1)) = (H.packet f).get ok :=
    Fin.snoc_last (α := fun _ => RealPacketField Tag F n b) _ _
  exact congrArg (fun Z => Z.core.tree.array) eq

end StageHistory

/-- Adjoin the positive leading quotient to the actual list of
scalars. Both signed zero coefficients of the new slot are the
selected leading coefficients, and its real factorization holds
throughout the admitted product room. The original anchor hit
passes to the computed tail.
Source: `05-elimination.tex:687–705,710–722`. -/
theorem Endpoint.adjoin_normalized (X : Endpoint source) (i : Fin (X.d + 1))
    (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (calculus : Packages.FormulaPacketClosure source) :
    ∃ (ok : (X.history.packet (X.division i nz)).isSome)
      (pos : ((X.history.packet (X.division i nz)).get ok).Positive)
      (store : Stage.canStore X.slots X.anchors (X.division i nz) ok),
      let H := X.history.absorb (X.division i nz) (X.division_wellFormed i nz) ok pos store
      let C := X.history.storeSegment (X.division i nz) (X.division_wellFormed i nz) ok pos store
      let G := H.endpoint.slots (Fin.last (X.d + 1))
      C.Hits ∧ (X.history.Through → H.Through) ∧
      (∀ sign, (G.core.tree.array sign).coeff 0 =
        ((X.slots i).core.tree.array sign).coeff (X.firstExponent i nz)) ∧
      ∀ x ∈ H.endpoint.field.core.realDomain,
        (X.slots i).value x = X.field.monomial (X.firstExponent i nz) x * G.value x := by
  obtain ⟨ok,pos,store,_,coeff,actual⟩ := X.leading_normalization calculus i nz
  let f := X.division i nz
  have adm := X.division_wellFormed i nz
  refine ⟨ok,pos,store,X.history.storeSegment_hits f adm ok pos store,
    X.history.absorb_through f adm ok pos store,?_,?_⟩
  · intro sign
    rw [X.history.appended_array f adm ok pos store]
    exact coeff sign
  · intro x hx
    rw [X.history.appended_value f adm ok pos store]
    exact actual x ((Stage.store_domain X.slots X.anchors f ok store 0).subset hx)

#print axioms Endpoint.adjoin_normalized

end Hilbert16.CleanRoom
