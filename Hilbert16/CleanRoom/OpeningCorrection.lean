import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.FactoredUnit
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratedFactor
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.HitPureWidth
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningCharges
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredTaylorDivisor
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.UnitCalls
/-! # The Taylor units for all charged monomials of the opening

Read the reverse store at the transverse index of the actual
zero section. On both kinds of opening the defining equation and
the power bounds at the center hit give the relative unit, and
its inverse times the opposite monomial gives a reciprocal.
Source: `05-elimination.tex:233–245,264–317,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r depth cnt : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {γ : Fin cnt → Space J.m}

theorem openingEquation.factor {h : I.Earlier E} (eq : R.openingEquation h time) :
    (∃ j : Fin E.n, ∀ x ∈ E.field.core.realDomain,
      I.inputAt E h x R.augmented.transverseIndex =
        R.widthPower (I.inputAt E h x) * x (Fin.castAdd E.k j)) ∨
    (∃ sign : Bool, R.PromotionEquation h sign) := by
  unfold openingEquation at eq
  cases mode : R.mode with
  | thickness =>
    rw [mode] at eq
    obtain ⟨j, heq⟩ := eq
    exact .inl ⟨j, heq.2.2⟩
  | promotion _ _ q _ =>
    rw [mode] at eq
    exact .inr ⟨q.sign, eq⟩

set_option maxHeartbeats 1500000 in
theorem storedReverse.correction (calculus : Packages.FormulaPacketClosure source)
    (sourceMap : I.Earlier E) (hm : I.m = E.m)
    (stored : R.storedReverse sourceMap depth γ) (equation : R.openingEquation sourceMap time)
    (hd : 0 < depth) (same : J.m = I.m) (t : Fin cnt)
    (charge : Factors.moderate (γ t) (fun i => J.field.scale (R.hit i)) R.referenceTransverse)
    (support : R.inSpan (γ t)) :
    let ν := γ t ∘ Fin.cast same.symm
    let T := reverseTaylor R.augmented.transverseIndex depth (monomialValue I.field ν)
    ∃ G H : PacketFormula (E.d + 1) E.n E.m E.k,
      let product := H.mul (.monomial (-(ν ∘ Fin.cast hm.symm)))
      R.coveredFormula G ∧ R.coveredFormula H ∧ G.calls = [] ∧ E.unitCalls H ∧
      Correction E (some G) ∧ Correction E (some H) ∧ Stage.wellFormed E.slots E.anchors product ∧
      ∀ y ∈ E.field.core.realDomain,
        let x := I.inputAt E sourceMap y
        E.history.value G y = T x / monomialValue I.field ν x ∧
        E.history.value product y = (T x)⁻¹ := by
  have sectionMap := R.augmented.2.2.2.1
  have zero := sectionMap.trans C.earlier
  have charge' := sectionMap.pull_moderate same C.earlier charge
  have pure := zero.pure_width_moderate calculus R.regular R.mode.power R.zeroHit_width charge'
  obtain ⟨_, w, hw, stores⟩ := stored
  have hw' : w = Fin.cast R.augmented.1.symm (Fin.last J.n) := Fin.ext hw
  subst w
  have step := equation.factor
  obtain ⟨G, form, good, value, positive, formed, inverse⟩ :=
    zero.stored_taylor_divisor sourceMap calculus R.regular R.power_pos pure step hd
      (stores.2.1 t).stores hm.symm
  have charged : R.generatedFactor (γ t) := ⟨centerCharge.of_hit rfl charge, support⟩
  have arg := ((charged.reindex same.symm).reindex hm.symm).neg.covered
  have half := (generatedFactor.half R calculus).reindex hm.symm
  have paid : R.coveredFormula G := by
    obtain ⟨i, rfl⟩ := form
    exact coveredFormula.add (.monomial .zero)
      (.mul (.mul (.add (.mul .base (.monomial arg)) .const) (.monomial half.neg.covered))
        (.monomial half.covered))
  have inv : R.coveredFormula G.unitInverse := coveredFormula.analytic (fun _ => paid)
  have none : G.calls = [] := by
    obtain ⟨i, rfl⟩ := form
    rfl
  have singles : E.unitCalls G.unitInverse := (Endpoint.unitCalls.empty none).inverse good
  exact ⟨G, G.unitInverse, paid, inv, none, singles, good, positive, formed, fun y hy => ⟨value y hy, inverse y hy⟩⟩

#print axioms openingEquation.factor
#print axioms storedReverse.correction

end Hilbert16.CleanRoom.LiftRequest
