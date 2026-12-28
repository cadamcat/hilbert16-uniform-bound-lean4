import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.UnitCalls
import Hilbert16.CleanRoom.UnitRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Storing the common regular reciprocal

All factors use the reverse polynomials on the same independent
chart. Store one analytic reciprocal on its actual input room.
The domain of that packet gives the nonvanishing needed for
every later reading of a factor.
Source: `04-calculus.tex:197–209,223–241`,
`05-elimination.tex:264–281,283–317,408–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r depth cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {γ : Fin cnt → Space J.m}

set_option maxHeartbeats 2100000 in
theorem storedReverse.store_product (calculus : Packages.FormulaPacketClosure source)
    (stored : R.storedReverse h depth γ) (equation : R.openingEquation h time)
    (hd : 0 < depth) :
    ∃ (g : E.Expression) (adm : Stage.wellFormed E.slots E.anchors g)
        (ok : (E.history.packet g).isSome) (pos : ((E.history.packet g).get ok).Positive)
        (can : Stage.canStore E.slots E.anchors g ok),
      R.coveredFormula g ∧ E.unitCalls g ∧ g.calls ≠ [] ∧
        R.storedProduct (h.trans (E.history.storeSegment g adm ok pos can).earlier) depth γ := by
  have same := stored.choose
  obtain ⟨G, cost, none, test, read⟩ :=
    stored.product calculus equation hd same (R.divisorIndices γ) (Finset.Subset.refl _)
  have good := test.inverse calculus
  obtain ⟨g, eq, adm, ok, pos, _⟩ := good
  obtain rfl := eq_of_heq eq
  have can : Stage.canStore E.slots E.anchors G.unitInverse ok := by
    obtain ⟨_, _, ready⟩ := (calculus.1 E).1 _ adm
    exact (ready pos).1
  refine ⟨G.unitInverse, adm, ok, pos, can, coveredFormula.analytic (fun _ => cost),
    (Endpoint.unitCalls.empty none).inverse test, ?_, ?_⟩
  · simp [PacketFormula.unitInverse, PacketFormula.calls]
  intro other
  let S := E.history.storeSegment G.unitInverse adm ok pos can
  refine ⟨Fin.last (E.d + 1), fun x hx => ?_⟩
  have onDomain : x ∈ ((E.history.packet G.unitInverse).get ok).core.realDomain := by
    exact (Stage.store_domain E.slots E.anchors G.unitInverse ok can 0).subset hx
  have old := S.earlier.inside x hx
  rw [E.history.absorb_inputAt G.unitInverse adm ok pos can S.earlier] at old
  have actual : E.history.value G x = R.commonProduct depth other γ (I.inputAt E h x) :=
    read x old
  have nz := Correction.ne_zero_of_inverse (E := E) (f := G) (ok := ok) onDomain
  have unchanged : I.inputAt _ (h.trans S.earlier) x = I.inputAt E h x := by
    rw [Endpoint.inputAt_trans h S.earlier, Function.comp_apply]
    exact congrArg (I.inputAt E h)
      (congrFun (E.history.absorb_inputAt G.unitInverse adm ok pos can S.earlier) x)
  rw [unchanged, ← actual]
  refine ⟨nz, ?_⟩
  exact (E.history.store_last_value G.unitInverse adm ok pos can x hx).trans
    (G.eval_unitInverse _ _ _)

#print axioms storedReverse.store_product

end Hilbert16.CleanRoom.LiftRequest
