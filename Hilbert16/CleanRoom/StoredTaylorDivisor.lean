import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactoredUnit
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredTaylorUnit
/-! # A replayed reciprocal using only a regular inverse

Take the inverse of the computed Taylor unit and multiply by the
opposite monomial. The resulting formula evaluates exactly to
the inverse of the stored polynomial. The analytic inverse sees
the unit of limiting value one.
Source: `05-elimination.tex:264–281,283–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E Z : Endpoint source}
  {γ : Space I.m} {v : StageWidth I} {power depth : ℕ}
  {w : Fin I.n}

theorem stored_taylor_divisor (h : I.Earlier E) (g : I.Earlier Z)
    (calculus : Packages.FormulaPacketClosure source)
    (reg : v.Regular I) (hp : 0 < power)
    (moderate : Factors.moderate γ (I.field.scale ∘ I.inputAt E h ∘ E.anchors.point)
      (monomialValue I.field v.exponent ∘ I.inputAt E h ∘ E.anchors.point))
    (equation :
      (∃ j : Fin Z.n, ∀ x ∈ Z.field.core.realDomain, I.inputAt Z g x (Fin.castAdd I.k w) =
        v.current I (I.inputAt Z g x) ^ power * x (Fin.castAdd Z.k j)) ∨
      (∃ sign : Bool, ∀ x ∈ Z.field.core.realDomain, I.inputAt Z g x (Fin.castAdd I.k w) =
        v.current I (I.inputAt Z g x) ^ power * lateralSign sign))
    (hd : 0 < depth) (stored : g.Stores ((PacketFormula.monomial γ).reverseTaylor w depth))
    (same : Z.m = I.m) :
    ∃ F : PacketFormula (Z.d + 1) Z.n Z.m Z.k,
      let G := F.unitInverse
      let product := G.mul (.monomial (-(γ ∘ Fin.cast same)))
      (∃ i : Fin (Z.d + 1), F =
        ((PacketFormula.base i).mul (.monomial (-(γ ∘ Fin.cast same)))).factoredUnit
          (halfExponent v.exponent ∘ Fin.cast same)) ∧
      Correction Z (some F) ∧
      (∀ y ∈ Z.field.core.realDomain,
        let x := I.inputAt Z g y
        Z.history.value F y = reverseTaylor (Fin.castAdd I.k w) depth (monomialValue I.field γ) x /
          monomialValue I.field γ x) ∧
      Correction Z (some G) ∧ Stage.wellFormed Z.slots Z.anchors product ∧
      ∀ y ∈ Z.field.core.realDomain,
        let x := I.inputAt Z g y
        Z.history.value product y =
          (reverseTaylor (Fin.castAdd I.k w) depth (monomialValue I.field γ) x)⁻¹ := by
  obtain ⟨F, form, test, read⟩ := h.stored_taylor_unit g calculus reg hp moderate equation hd stored
  refine ⟨F, form, test, read, test.inverse calculus, ⟨test.admissible_inverse, trivial⟩, ?_⟩
  intro y hy
  have inv : Z.history.value F.unitInverse y = (Z.history.value F y)⁻¹ :=
    F.eval_unitInverse _ _ _
  let x := I.inputAt Z g y
  have nz : monomialValue I.field γ x ≠ 0 := (Real.exp_pos _).ne'
  change Z.history.value F.unitInverse y *
    Factors.exponential (-(γ ∘ Fin.cast same)) (Z.field.scale y) = _
  rw [inv, read y hy, Factors.exponential_neg]
  have eq : Factors.exponential (γ ∘ Fin.cast same) (Z.field.scale y) = monomialValue I.field γ x :=
    g.monomial_back same γ y hy
  rw [eq, inv_div, div_eq_mul_inv]
  change (monomialValue I.field γ x * _) * (monomialValue I.field γ x)⁻¹ = _
  rw [mul_comm (monomialValue I.field γ x), mul_assoc, mul_inv_cancel₀ nz, mul_one]

#print axioms stored_taylor_divisor

end Hilbert16.CleanRoom.Endpoint.Earlier
