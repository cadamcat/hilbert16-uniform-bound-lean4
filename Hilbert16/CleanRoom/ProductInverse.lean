import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.OpeningCorrection
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.UnitCalls
import Hilbert16.CleanRoom.UnitRoom
/-! # Reading an individual reciprocal from the common denominator

On the room of the stored regular inverse its argument is
nonzero. Multiplication by the product with one omitted factor
recovers precisely the reciprocal of that factor. On every
later chart this expression uses no further analytic operation.
Source: `05-elimination.tex:264–281,283–317,408–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r depth cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {γ : Fin cnt → Space J.m}

private theorem reciprocal_factor {s : Finset (Fin cnt)} {t : Fin cnt} (mem : t ∈ s)
    (v : Fin cnt → ℝ) (nz : (∏ i ∈ s, v i) ≠ 0) :
    (∏ i ∈ s, v i)⁻¹ * (∏ i ∈ s.erase t, v i) = (v t)⁻¹ := by
  rw [← Finset.mul_prod_erase s v mem] at nz ⊢
  have rest := right_ne_zero_of_mul nz
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ rest, mul_one]

set_option maxHeartbeats 2100000 in
theorem storedProduct.individual (calculus : Packages.FormulaPacketClosure source)
    (saved : R.storedProduct h depth γ)
    (stored : R.storedReverse h depth γ) (equation : R.openingEquation h time)
    (hd : 0 < depth) (same : J.m = I.m) (t : Fin cnt)
    (charge : Factors.moderate (γ t) (fun i => J.field.scale (R.hit i)) R.referenceTransverse)
    (support : R.inSpan (γ t)) :
    ∃ H : E.Expression, R.coveredFormula H ∧ H.calls = [] ∧ Correction E (some H) ∧
      ∀ y ∈ E.field.core.realDomain, E.history.value H y =
        (R.taylorRatio depth same (γ t) (I.inputAt E h y))⁻¹ := by
  classical
  have mem : t ∈ R.divisorIndices γ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, charge, support⟩
  obtain ⟨j, read⟩ := saved same
  obtain ⟨H, cost, none, test, value⟩ := stored.product calculus equation hd same
    ((R.divisorIndices γ).erase t) (Finset.erase_subset _ _)
  let v : E.Expression := (PacketFormula.base j).mul H
  have result (y) (hy : y ∈ E.field.core.realDomain) :
      E.history.value v y = (R.taylorRatio depth same (γ t) (I.inputAt E h y))⁻¹ := by
    change (E.slots j).value y * E.history.value H y = _
    rw [(read y hy).2, value y hy]
    exact reciprocal_factor mem (fun i => R.taylorRatio depth same (γ i) (I.inputAt E h y))
      (read y hy).1
  obtain ⟨G, _, _, _, _, _, good, _, _, exactValue⟩ :=
    storedReverse.correction calculus h h.current.choose.symm stored equation hd same t charge support
  refine ⟨v, coveredFormula.mul .base cost, ?_, ?_, result⟩
  · simp only [v, PacketFormula.calls, none, List.nil_append]
  · have formed : Stage.wellFormed E.slots E.anchors v := ⟨trivial, test.formed⟩
    refine (good.inverse calculus).of_room_eq calculus formed ?_
    intro y hy
    have inv : E.history.value G.unitInverse y = (E.history.value G y)⁻¹ :=
      G.eval_unitInverse _ _ _
    rw [inv, (exactValue y hy).1, result y hy]
    rfl

#print axioms storedProduct.individual

end Hilbert16.CleanRoom.LiftRequest
