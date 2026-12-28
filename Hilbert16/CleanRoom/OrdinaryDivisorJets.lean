import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerTransfer
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.OrdinaryInverseJets
import Hilbert16.CleanRoom.OrdinaryReciprocal
import Hilbert16.CleanRoom.OrdinaryStoredJets
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionPolynomial
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # The finite loss for the ordinary jets of an inverted term

Only the old power bound and the requested order enter the loss.
The reverse polynomial used in the numerator comparison is the
one inverted in the already computed expression.
Source: `05-elimination.tex:264–281,283–317,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy B depth : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time s : ℕ → ℕ} {h : I.Earlier E} {ν : Space J.m} {p : CommonInputs U E R.mode.fresh}
  {old : J.Earlier U} {proj : CommonInputs J I 1}
  {H : PacketFormula (E.d + 1) E.n E.m E.k}

set_option maxHeartbeats 1900000 in
theorem ordinaryInputJets.divisor (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (one : 1 ≤ order)
    (track : Tracks U.anchors.point U.b (p.project ∘ E.anchors.point) s)
    (inside : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ U.field.core.realDomain)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (same : J.m = I.m) (other : U.m = J.m) (dim : E.m = I.m)
    (nn : 0 ≤ exponentOfCoordinates J.m ν)
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (prior : R.ordinaryInputJets h old p proj (B + 4) (order + 1)
      (accuracy + reciprocalLoss (B + 5) order))
    (hd : order + (accuracy + reciprocalLoss (B + 5) order) ≤ depth)
    (test : Correction E (some H))
    (read : ∀ y ∈ E.field.core.realDomain,
      let a := ν ∘ Fin.cast same.symm
      E.history.value (H.mul (.monomial (-(a ∘ Fin.cast dim)))) y =
        (reverseTaylor R.augmented.transverseIndex depth (monomialValue I.field a)
          (I.inputAt E h y))⁻¹) :
    R.ordinaryJets h p (B + 4) order accuracy ((B + 5) * (order + 1))
      (U.history.value (.monomial (-(ν ∘ Fin.cast other))))
      (E.history.value (H.mul (.monomial (-((ν ∘ Fin.cast same.symm) ∘ Fin.cast dim))))) := by
  let a := ν ∘ Fin.cast same.symm
  let v := reverseTaylor R.augmented.transverseIndex depth (monomialValue I.field a) ∘ I.inputAt E h
  have large : B + 4 < accuracy + reciprocalLoss (B + 5) order := by
    have step : B + 5 + 1 ≤ (B + 5 + 1) * (order + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos order)
    unfold reciprocalLoss
    omega
  obtain ⟨ok, pos⟩ := J.nonnegative_packet calculus ν nn
  obtain ⟨ok', pos'⟩ := I.nonnegative_packet calculus a (exponent_nonnegative_cast same ν nn)
  have close : R.ordinaryJets h p (B + 4) order (accuracy + reciprocalLoss (B + 5) order)
      0 (monomialValue U.field (ν ∘ Fin.cast other)) v := by
    refine prior.stored calculus equation track inside (by omega) one large hd
      (.monomial a) ok' pos' (.monomial ν) ok pos ?_ _ (old.monomial_back other ν) _ (fun _ _ => rfl)
    intro x hx
    have atZero := R.augmented.monomial_project proj lower R.augmented.transverseIndex
      rfl same.symm a x hx
    simp only [a, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] at atZero
    exact atZero
  rw [show U.history.value (.monomial (-(ν ∘ Fin.cast other))) =
      fun x => (monomialValue U.field (ν ∘ Fin.cast other) x)⁻¹ from funext (monomialValue_neg _ _)]
  exact close.inverse calculus equation one (by omega) same dim low test read

#print axioms ordinaryInputJets.divisor

end Hilbert16.CleanRoom.LiftRequest
