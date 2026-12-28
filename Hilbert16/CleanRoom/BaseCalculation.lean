import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InteriorPowers
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryInverseValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryStoredJets
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredEstimates
import Hilbert16.CleanRoom.StoredJetValues
import Hilbert16.CleanRoom.StoredOperands
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.TrackedRegime
/-! # The initial slot assignment throughout a Taylor calculation

Read exactly the reverse Taylor slot prescribed for each base
scalar. This remains a valid comparison at later positions
through the comparison of the lower input maps.
Source: `05-elimination.tex:264–281,309–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw o a B budget depth cnt size : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ} {slot : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1} {γs : Fin cnt → Space U.m} {ν : Fin size → Space J.m}

set_option maxHeartbeats 1800000 in
theorem comparedAt.initial_pair (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedAt h dim old after p proj time R.ambientReferenceTransverse pw budget γs)
    (inside : R.interiorPowers h dim pw)
    (equation : R.openingEquation h time) (power : 1 ≤ pw) (one : 1 ≤ o)
    (large : pw < a) (paid : B + 4 < a) (stored : R.storedReverse h depth ν)
    (enough : o + 1 + leafAccuracy B o a ≤ budget) (hd : o + leafAccuracy B o a ≤ depth)
    (prior : R.ordinaryInputJets h old p proj (B + 4) (o + 1) (leafAccuracy B o a))
    (i : Fin (U.d + 1)) (hi : i.val ≤ J.d) :
    ∃ j : Fin (E.d + 1), j.val = I.d + 1 + i.val ∧
      R.bothEstimates h dim p pw B o a 0 (U.slots i).value (E.slots j).value := by
  have test := row.test_inputs power
  have le := leafAccuracy.ge B o a
  have lower := (prior.charged calculus equation).weaken calculus equation
    (by omega : a + 1 ≤ B + 2 + (B + 2 + a) + 1 + 1)
  obtain ⟨j, count, near, _⟩ := row.stored_base calculus inside equation power one
    (by omega) large (by omega) lower stored i hi
  let l : Fin (J.d + 1) := ⟨i.val, Nat.lt_succ_of_le hi⟩
  let s := Fin.cast (congrArg Nat.succ R.augmented.2.2.1.symm) l
  obtain ⟨k, hk, value⟩ := stored.base_value s
  obtain rfl : j = k := Fin.ext (count.trans hk.symm)
  obtain ⟨_, tr⟩ := test.2.2.2.2.2.2
  refine ⟨j, count, ⟨near.1, near.2.1⟩, ?_⟩
  exact (prior.weaken calculus equation le_rfl le).stored calculus
    equation tr test.admitted (by omega) one paid (by omega : o + a ≤ depth)
    (.base s) rfl (I.history.positive s) (.base l) rfl (J.history.positive l)
    (R.augmented.slot_project proj row.2.2.2.1 R.augmented.transverseIndex rfl s l rfl)
    (U.slots i).value (old.slot l i rfl) (E.slots j).value value

set_option maxHeartbeats 1800000 in
theorem comparedAt.initial_leaf (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedAt h dim old after p proj time R.ambientReferenceTransverse pw budget γs)
    (inside : R.interiorPowers h dim pw)
    (equation : R.openingEquation h time) (power : 1 ≤ pw) (one : 1 ≤ o)
    (large : pw < a) (paid : B + 4 < a) (stored : R.storedReverse h depth ν)
    (enough : o + 1 + leafAccuracy B o a ≤ budget) (hd : o + leafAccuracy B o a ≤ depth)
    (prior : R.ordinaryInputJets h old p proj (B + 4) (o + 1) (leafAccuracy B o a))
    (i : Fin (U.d + 1)) (hi : i.val ≤ J.d) (assign : slot i.val = I.d + 1 + i.val) :
    R.evaluates h dim p slot pw B order accuracy o a 0 (.base i) ∅ := by
  obtain ⟨j, same, readings⟩ := row.initial_pair calculus inside equation power one
    large paid stored enough hd prior i hi
  exact evaluates.base (assign.trans same.symm) readings

#print axioms comparedAt.initial_pair
#print axioms comparedAt.initial_leaf

end Hilbert16.CleanRoom.LiftRequest
