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
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningCorrection
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.UnitCalls
import Hilbert16.CleanRoom.UnitRoom
/-! # The common denominator of the regular Taylor units

Collect the moderate divisors from the finite reverse list.
The product of their relative Taylor units has coefficient
one and uses only arithmetic on the reverse slots and the
current monomials. Compute it before the old changes begin.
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

open Classical in
def divisorIndices (R : LiftRequest X I L) (γ : Fin cnt → Space J.m) : Finset (Fin cnt) :=
  Finset.univ.filter fun t =>
    Factors.moderate (γ t) (fun i => J.field.scale (R.hit i)) R.referenceTransverse ∧
      R.inSpan (γ t)

def taylorRatio (R : LiftRequest X I L) (depth : ℕ) (same : J.m = I.m)
    (δ : Space J.m) (x : Space (I.n + I.k)) : ℝ :=
  let v := monomialValue I.field (δ ∘ Fin.cast same.symm)
  reverseTaylor R.augmented.transverseIndex depth v x / v x

def commonProduct (R : LiftRequest X I L) (depth : ℕ) (same : J.m = I.m)
    (γ : Fin cnt → Space J.m) (x : Space (I.n + I.k)) : ℝ :=
  ∏ i ∈ R.divisorIndices γ, R.taylorRatio depth same (γ i) x

def storedProduct (R : LiftRequest X I L) (h : I.Earlier E)
    (depth : ℕ) (γ : Fin cnt → Space J.m) : Prop :=
  ∀ same : J.m = I.m, ∃ j : Fin (E.d + 1), ∀ x ∈ E.field.core.realDomain,
    let product := R.commonProduct depth same γ (I.inputAt E h x)
    product ≠ 0 ∧ (E.slots j).value x = product⁻¹

theorem storedProduct.extend (saved : R.storedProduct h depth γ) (tail : E.Earlier Z) :
    R.storedProduct (h.trans tail) depth γ := by
  intro same
  obtain ⟨j, read⟩ := saved same
  refine ⟨Fin.castLE (Nat.succ_le_succ tail.d_le) j, fun x hx => ?_⟩
  rw [Endpoint.inputAt_trans h tail, tail.slot j _ rfl x hx]
  exact read _ (tail.inside x hx)

set_option maxHeartbeats 1500000 in
theorem storedReverse.product (calculus : Packages.FormulaPacketClosure source)
    (stored : R.storedReverse h depth γ) (equation : R.openingEquation h time)
    (hd : 0 < depth) (same : J.m = I.m) (s : Finset (Fin cnt)) (sub : s ⊆ R.divisorIndices γ) :
    ∃ G : E.Expression, R.coveredFormula G ∧ G.calls = [] ∧ Correction E (some G) ∧
      ∀ y ∈ E.field.core.realDomain, E.history.value G y =
        ∏ i ∈ s, R.taylorRatio depth same (γ i) (I.inputAt E h y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.monomial 0, .monomial .zero, rfl, Correction.empty_product E calculus, ?_⟩
    intro y _
    change monomialValue E.field 0 y = _
    simp [monomialValue]
  | @insert t s fresh ih =>
    have charge := sub (Finset.mem_insert_self t s)
    obtain ⟨_, moderate, support⟩ := Finset.mem_filter.mp charge
    obtain ⟨G, _, paid, _, none, _, good, _, _, read⟩ :=
      storedReverse.correction calculus h h.current.choose.symm stored equation hd same t moderate support
    obtain ⟨H, cost, empty, test, value⟩ :=
      ih (fun i hi => sub (Finset.mem_insert_of_mem hi))
    refine ⟨G.mul H, paid.mul cost, (by simp only [PacketFormula.calls, none, empty, List.nil_append]),
      good.mul calculus test, ?_⟩
    intro y hy
    change E.history.value G y * E.history.value H y = _
    rw [Finset.prod_insert fresh, (read y hy).1, value y hy]
    rfl

#print axioms storedProduct.extend
#print axioms storedReverse.product

end Hilbert16.CleanRoom.LiftRequest
