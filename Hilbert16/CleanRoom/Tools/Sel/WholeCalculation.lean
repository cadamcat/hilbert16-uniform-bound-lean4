import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryInverseValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryStoredJets
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionPolynomial
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredJet
import Hilbert16.CleanRoom.StoredJetValues
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.CorrectionRequest
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchLeaves
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PowerDivisor
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.RelativeScalar
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.StoredEstimates
import Hilbert16.CleanRoom.Tools.Sel.StoredOperands
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WholeCalculation
import Hilbert16.Retest.PrefixSupport
/-! # The common request at a whole positive reading, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,305–317,439–493`.  -/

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

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2200000 in

theorem comparedAtSel.whole_pair (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget γs)
    (inside : R.interiorPowersSel fr h dim pw)
    (equation : R.openingEquation h time) (power : 1 ≤ pw) (one : 1 ≤ o)
    (large : pw < a) (paid : B + 4 < a) (stored : R.storedReverse h depth ν)
    (enough : o + 1 + leafAccuracy B o a ≤ budget) (hd : o + leafAccuracy B o a ≤ depth)
    (prior : R.ordinaryInputJets h old p proj (B + 4) (o + 1) (leafAccuracy B o a))
    (other : U.m = J.m) (t : Fin size) (nn : 0 ≤ exponentOfCoordinates J.m (ν t)) :
    let γ := ν t ∘ Fin.cast other
    ∃ j : Fin (E.d + 1), j.val = I.d + (I.d + 1) + 1 + t.val ∧
      R.bothEstimatesSel fr h dim p pw B o a 0 (monomialValue U.field γ) (E.slots j).value := by
  intro γ
  have test := row.test_inputs power
  have same := stored.choose
  let c := ν t ∘ Fin.cast same.symm
  have le := leafAccuracy.ge B o a
  have lower := (prior.charged calculus equation).weaken calculus equation
    (by omega : a + 1 ≤ B + 2 + (B + 2 + a) + 1 + 1)
  obtain ⟨j, count, near, _⟩ := row.stored_monomial calculus inside equation power one
    (by omega) large (by omega) lower stored other t nn
  obtain ⟨l, hl, value⟩ := stored.monomial_value same t
  obtain rfl : j = l := Fin.ext (count.trans hl.symm)
  obtain ⟨_, tr⟩ := test.2.2.2.2.2.2
  obtain ⟨ok, pos⟩ := J.nonnegative_packet calculus (ν t) nn
  obtain ⟨ok', pos'⟩ := I.nonnegative_packet calculus c (exponent_nonnegative_cast same (ν t) nn)
  have both : R.bothEstimatesSel fr h dim p pw B o a 0
      (monomialValue U.field γ) (E.slots j).value := by
    refine ⟨⟨near.1, near.2.1⟩, (prior.weaken calculus equation le_rfl le).stored calculus
      equation tr test.admitted (by omega) one paid (by omega : o + a ≤ depth)
      (.monomial c) ok' pos' (.monomial (ν t)) ok pos ?_ _ (old.monomial_back other (ν t)) _ value⟩
    intro x hx
    have read := R.augmented.monomial_project proj row.2.2.2.1 R.augmented.transverseIndex
      rfl same.symm c x hx
    simp only [c, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] at read
    exact read
  exact ⟨j, count, both⟩

set_option maxHeartbeats 2200000 in

theorem comparedAtSel.whole_leaf (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget γs)
    (inside : R.interiorPowersSel fr h dim pw)
    (equation : R.openingEquation h time) (power : 1 ≤ pw) (one : 1 ≤ o)
    (large : pw < a) (paid : B + 4 < a) (stored : R.storedReverse h depth ν)
    (enough : o + 1 + leafAccuracy B o a ≤ budget) (hd : o + leafAccuracy B o a ≤ depth)
    (prior : R.ordinaryInputJets h old p proj (B + 4) (o + 1) (leafAccuracy B o a))
    (other : U.m = J.m) (t : Fin size) (nn : 0 ≤ exponentOfCoordinates J.m (ν t)) :
    let γ := ν t ∘ Fin.cast other
    R.evaluatesSel fr h dim p slot pw B order accuracy o a ((B + 5) * (o + 1)) (.monomial γ) {γ} := by
  intro γ
  have test := row.test_inputs power
  obtain ⟨j, count, both⟩ := row.whole_pair calculus inside equation power one large paid
    stored enough hd prior other t nn
  refine ⟨.base j, ⟨trivial, coveredFormula.base, carriesCalls.empty rfl rfl⟩, both.weaken calculus equation test le_rfl le_rfl (Nat.zero_le _), ?_⟩
  intro Z V next τ _
  obtain ⟨⟨_, ordered⟩, tail, _⟩ := next
  refine matchedFormulaSel.whole (exponent_nonnegative_cast other.symm _ nn) ⟨.jet ?_⟩
  rw [count]
  exact ordered.jet (stored.extend tail) (by omega) other t nn

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.whole_pair
#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.whole_leaf
