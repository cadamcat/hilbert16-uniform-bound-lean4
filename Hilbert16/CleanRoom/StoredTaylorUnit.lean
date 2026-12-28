import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedDomain
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactoredUnit
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TransverseTaylorBound
import Hilbert16.Retest.PrefixSupport
/-! # A relative monomial correction computed from the reverse store

Use the stored polynomial and the inverse current monomial. The
quotient minus one is divisible, in the real boundedness test,
by a strict half power of the opening monomial. Factoring it out
gives the regular unit on both determinations.
Source: `05-elimination.tex:264–281,283–317,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E Z : Endpoint source}
  {γ : Space I.m} {v : StageWidth I} {power depth : ℕ}
  {w : Fin I.n}

theorem Endpoint.Earlier.monomial_back (g : I.Earlier Z) (same : Z.m = I.m)
    (γ : Space I.m) (y : Space (Z.n + Z.k)) (hy : y ∈ Z.field.core.realDomain) :
    monomialValue Z.field (γ ∘ Fin.cast same) y = monomialValue I.field γ (I.inputAt Z g y) := by
  have h := g.read_monomial same (γ ∘ Fin.cast same) y hy
  have eq : (γ ∘ Fin.cast same) ∘ Fin.cast same.symm = γ := by
    funext j
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  rw [eq] at h
  exact h.symm

set_option maxHeartbeats 1300000 in
theorem Endpoint.Earlier.stored_taylor_unit (h : I.Earlier E) (g : I.Earlier Z)
    (calculus : Packages.FormulaPacketClosure source)
    (reg : v.Regular I) (hp : 0 < power)
    (moderate : Factors.moderate γ (I.field.scale ∘ I.inputAt E h ∘ E.anchors.point)
      (monomialValue I.field v.exponent ∘ I.inputAt E h ∘ E.anchors.point))
    (equation :
      (∃ j : Fin Z.n, ∀ x ∈ Z.field.core.realDomain, I.inputAt Z g x (Fin.castAdd I.k w) =
        v.current I (I.inputAt Z g x) ^ power * x (Fin.castAdd Z.k j)) ∨
      (∃ sign : Bool, ∀ x ∈ Z.field.core.realDomain, I.inputAt Z g x (Fin.castAdd I.k w) =
        v.current I (I.inputAt Z g x) ^ power * lateralSign sign))
    (hd : 0 < depth) (stored : g.Stores ((PacketFormula.monomial γ).reverseTaylor w depth)) :
    ∃ G : PacketFormula (Z.d + 1) Z.n Z.m Z.k,
      (∃ i : Fin (Z.d + 1), G =
        ((PacketFormula.base i).mul (.monomial (-(γ ∘ Fin.cast g.current.choose)))).factoredUnit
          (halfExponent v.exponent ∘ Fin.cast g.current.choose)) ∧
      Correction Z (some G) ∧ ∀ y ∈ Z.field.core.realDomain,
        let x := I.inputAt Z g y
        Z.history.value G y = reverseTaylor (Fin.castAdd I.k w) depth (monomialValue I.field γ) x /
          monomialValue I.field γ x := by
  obtain ⟨same, _⟩ := g.current
  obtain ⟨i, read⟩ := stored
  let δ := halfExponent v.exponent ∘ Fin.cast same
  let f : PacketFormula (Z.d + 1) Z.n Z.m Z.k :=
    .mul (.base i) (.monomial (-(γ ∘ Fin.cast same)))
  have strict : 0 < exponentOfCoordinates Z.m δ := by
    have move {l l' : ℕ} (a : Space l) (e : l' = l) (pos : 0 < exponentOfCoordinates l a) :
        0 < exponentOfCoordinates l' (a ∘ Fin.cast e) := by
      subst l'
      exact pos
    exact move _ same (halfExponent_pos v.strict)
  have value (y) (hy : y ∈ Z.field.core.realDomain) :
      Z.history.value f y = reverseTaylor (Fin.castAdd I.k w) depth (monomialValue I.field γ)
        (I.inputAt Z g y) / monomialValue I.field γ (I.inputAt Z g y) := by
    change (Z.slots i).value y * Factors.exponential (-(γ ∘ Fin.cast same)) (Z.field.scale y) = _
    rw [Factors.exponential_neg, ← div_eq_mul_inv, read y hy, I.history.reverse_value]
    exact congrArg (_ / ·) (g.monomial_back same γ y hy)
  refine ⟨f.factoredUnit δ, ⟨i, rfl⟩, PacketFormula.factored_correction calculus strict
    (f := f) ⟨trivial, trivial⟩ ?_, ?_⟩
  · have bounded := h.transverse_taylor_bound g calculus reg hp moderate equation hd
    apply PacketFormula.BoundedNear.of_domain_eq (P := Z.field) (A := Z.anchors) bounded
    intro y hy
    change _ = (f.scaledDifference δ).eval (fun j => (Z.slots j).value) Z.field.scale y
    rw [PacketFormula.eval_scaledDifference]
    exact congrArg₂ (· / ·) (congrArg (· - 1) (value _ hy).symm)
      (g.monomial_back same (halfExponent v.exponent) y hy).symm
  · intro y hy
    exact (PacketFormula.eval_factoredUnit f δ (fun j => (Z.slots j).value)
      Z.field.scale y).trans (value y hy)

#print axioms Endpoint.Earlier.monomial_back
#print axioms Endpoint.Earlier.stored_taylor_unit

end Hilbert16.CleanRoom
