import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InteriorPowers
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.SectionPolynomial
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredEstimates
import Hilbert16.CleanRoom.StoredJet
import Hilbert16.CleanRoom.StoredJetValues
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.Retest.PrefixSupport
/-! # The initial operands at later stages

A base slot keeps its assigned number. A monomial reads the
corresponding jet before the first change of coordinates. Both
readings give the comparison at the same independent inputs,
before any subsequent implicit operation.
Source: `05-elimination.tex:264–281,305–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw order budget accuracy cnt size depth : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space U.m} {ν : Fin size → Space J.m}

set_option maxHeartbeats 1500000 in
theorem comparedAt.stored_base (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedAt h dim old after p proj time R.ambientReferenceTransverse pw budget γ)
    (powers : R.interiorPowers h dim pw) (equation : R.openingEquation h time)
    (power : 1 ≤ pw) (one : 1 ≤ order) (enough : order + 1 + accuracy ≤ budget)
    (paid : pw < accuracy) (hd : order + accuracy ≤ depth)
    (prior : R.ordinaryInputs h old p proj (accuracy + 1))
    (stored : R.storedReverse h depth ν) (i : Fin (U.d + 1)) (hi : i.val ≤ J.d) :
    ∃ j : Fin (E.d + 1), j.val = I.d + 1 + i.val ∧
      R.storedEstimates h dim p pw order accuracy (U.slots i).value (E.slots j).value ∧
      ∀ {Z : Endpoint source} (V : Segment X I Z) (slot : ℕ → ℕ), slot i.val = I.d + 1 + i.val →
        Nonempty (R.Operand V slot R.ambientReferenceTransverse pw order accuracy p (.base i) (.base j)) := by
  let l : Fin (J.d + 1) := ⟨i.val, Nat.lt_succ_of_le hi⟩
  let s := Fin.cast (congrArg Nat.succ R.augmented.2.2.1.symm) l
  obtain ⟨j, count, value⟩ := stored.base_value s
  refine ⟨j, count, ?_, fun _ _ same => ⟨.base (same.trans count.symm)⟩⟩
  have lower := row.2.2.2.1
  exact row.stored_estimates calculus powers equation power one enough paid hd prior
    (.base s) rfl (I.history.positive s) (.base l) rfl (J.history.positive l)
    (R.augmented.slot_project proj lower R.augmented.transverseIndex rfl s l rfl)
    (U.slots i).value (old.slot l i rfl) (E.slots j).value value

set_option maxHeartbeats 1600000 in
theorem comparedAt.stored_monomial (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedAt h dim old after p proj time R.ambientReferenceTransverse pw budget γ)
    (powers : R.interiorPowers h dim pw) (equation : R.openingEquation h time)
    (power : 1 ≤ pw) (one : 1 ≤ order) (enough : order + 1 + accuracy ≤ budget)
    (paid : pw < accuracy) (hd : order + accuracy ≤ depth)
    (prior : R.ordinaryInputs h old p proj (accuracy + 1))
    (stored : R.storedReverse h depth ν) (other : U.m = J.m)
    (i : Fin size) (nn : 0 ≤ exponentOfCoordinates J.m (ν i)) :
    let a := ν i ∘ Fin.cast other
    ∃ j : Fin (E.d + 1), j.val = I.d + (I.d + 1) + 1 + i.val ∧
      R.storedEstimates h dim p pw order accuracy (monomialValue U.field a) (E.slots j).value ∧
      ∀ {Z : Endpoint source} {t : ℕ} (V : Segment X I Z) (slot : ℕ → ℕ),
        E.Earlier Z → R.orderedThrough V t →
        Nonempty (R.Operand V slot R.ambientReferenceTransverse pw order accuracy p
          (.monomial a) (.base j)) := by
  intro a
  have same := stored.choose
  let b := ν i ∘ Fin.cast same.symm
  obtain ⟨j, count, value⟩ := stored.monomial_value same i
  refine ⟨j, count, ?_, ?_⟩
  · obtain ⟨ok, pos⟩ := J.nonnegative_packet calculus (ν i) nn
    obtain ⟨ok', pos'⟩ := I.nonnegative_packet calculus b (exponent_nonnegative_cast same (ν i) nn)
    refine row.stored_estimates calculus powers equation power one enough paid hd prior
      (.monomial b) ok' pos' (.monomial (ν i)) ok pos ?_ _ (old.monomial_back other (ν i)) _ value
    intro x hx
    have read := R.augmented.monomial_project proj row.2.2.2.1 R.augmented.transverseIndex
      rfl same.symm b x hx
    simp only [b, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] at read
    exact read
  · intro Z t V slot tail ordered
    refine ⟨.jet ?_⟩
    rw [count]
    exact ordered.jet (stored.extend tail) (by omega) other i nn

#print axioms comparedAt.stored_base
#print axioms comparedAt.stored_monomial

end Hilbert16.CleanRoom.LiftRequest
