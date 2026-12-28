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
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactoredUnit
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.HitPureWidth
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NumeratorCorrection
import Hilbert16.CleanRoom.OpeningCorrection
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredJetValues
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.TransverseTaylorBound
import Hilbert16.Retest.PrefixSupport
/-! # The whole numerator of a width multiplier

The Taylor slot of the nonnegative collected exponent is
divided by the current numerator only inside the correction.
The division cancels in the outer product. The resulting
formula has the divisor of the structural width itself.
Source: `05-elimination.tex:264–281,283–317,419–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r depth cnt : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {γ : Fin cnt → Space J.m} {h : I.Earlier E}

set_option maxHeartbeats 1600000 in
theorem storedReverse.numerator (calculus : Packages.FormulaPacketClosure source)
    (stored : R.storedReverse h depth γ) (equation : R.openingEquation h time)
    (hd : 0 < depth) (same : J.m = I.m) (t : Fin cnt)
    (charge : Factors.moderate (γ t) (fun i => J.field.scale (R.hit i)) R.referenceTransverse)
    {j : Fin (E.d + 1)} (count : j.val = I.d + (I.d + 1) + 1 + t.val) :
    let ν := (γ t ∘ Fin.cast same.symm) ∘ Fin.cast h.current.choose
    Correction E (some ((PacketFormula.base (n := E.n) (k := E.k) j).mul (.monomial (-ν)))) := by
  intro ν
  let a := γ t ∘ Fin.cast same.symm
  let δ := halfExponent R.width.exponent ∘ Fin.cast h.current.choose
  let f : PacketFormula (E.d + 1) E.n E.m E.k := .mul (.base j) (.monomial (-ν))
  have sectionMap := R.augmented.2.2.2.1
  have zero := sectionMap.trans C.earlier
  have charge' := sectionMap.pull_moderate same C.earlier charge
  have pure := zero.pure_width_moderate calculus R.regular R.mode.power R.zeroHit_width charge'
  have strict : 0 < exponentOfCoordinates E.m δ := by
    have move {M N : ℕ} (a : Space M) (e : N = M) (pos : 0 < exponentOfCoordinates M a) :
        0 < exponentOfCoordinates N (a ∘ Fin.cast e) := by
      subst N
      exact pos
    exact move _ _ (halfExponent_pos R.width.strict)
  obtain ⟨l, idx, slot⟩ := stored.monomial_value same t
  obtain rfl : j = l := Fin.ext (count.trans idx.symm)
  have value (y) (hy : y ∈ E.field.core.realDomain) :
      E.history.value f y = reverseTaylor R.augmented.transverseIndex depth (monomialValue I.field a)
        (I.inputAt E h y) / monomialValue I.field a (I.inputAt E h y) := by
    change (E.slots j).value y * Factors.exponential (-ν) (E.field.scale y) = _
    rw [Factors.exponential_neg, ← div_eq_mul_inv, slot y hy]
    exact congrArg (_ / ·) (h.monomial_back h.current.choose a y hy)
  refine Correction.numerator (α := δ) calculus (PacketFormula.factored_correction
    (f := f) calculus strict ⟨trivial, trivial⟩ ?_)
  have bounded := zero.transverse_taylor_bound h calculus R.regular R.power_pos pure equation.factor hd
  apply PacketFormula.BoundedNear.of_domain_eq (P := E.field) (A := E.anchors) bounded
  intro y hy
  change _ = (f.scaledDifference δ).eval (fun j => (E.slots j).value) E.field.scale y
  rw [PacketFormula.eval_scaledDifference]
  exact congrArg₂ (· / ·) (congrArg (· - 1) (value _ hy).symm)
    (h.monomial_back h.current.choose (halfExponent R.width.exponent) y hy).symm

#print axioms storedReverse.numerator

end Hilbert16.CleanRoom.LiftRequest
