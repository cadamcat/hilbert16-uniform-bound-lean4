import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratedFactor
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.OpeningCorrection
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RegularFactorRoom
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredJetValues
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.EqualNew
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.Sel.WholeCalculation
import Hilbert16.CleanRoom.Tools.Sel.WidthRelativeBalls
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.UnitCalls
import Hilbert16.CleanRoom.WidthCorrection
import Hilbert16.CleanRoom.WidthRelativeBalls
import Hilbert16.Retest.PrefixSupport
/-! # The correction for a positive width factor, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,295–317,439–493,508–526`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B o a budget depth N : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {hk : I.k = E.k} {time slot : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1}

private theorem cast_order {l m n k : ℕ} (a : l = m) (b : m = n) (c : n = k)
    (γ : Space l) (strict : 0 < exponentOfCoordinates l γ) :
    let ν := ((γ ∘ Fin.cast a.symm) ∘ Fin.cast b.symm) ∘ Fin.cast c.symm
    HEq ν γ ∧ 0 < exponentOfCoordinates k ν := by
  subst m n k
  exact ⟨HEq.rfl, strict⟩

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 3300000 in

theorem assignedAtSel.width_correction (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (prev : R.assignedAtSel fr h hk old after p proj time slot pw B budget depth)
    (γ : Space U.m) (strict : 0 < exponentOfCoordinates U.m γ)
    (width : γ ∘ Fin.cast old.current.choose.symm ∈ Factors.inventory J.F J.instructions C.changes)
    (one : 1 ≤ o) (ho : order ≤ o) (large : pw < a) (paid : B + 4 < a)
    (comparison : widthAccuracy B order accuracy ≤ a)
    (enough : o + 1 + leafAccuracy B o a ≤ budget) :
    ∃ (ν : Space E.m) (G : E.Expression), HEq ν γ ∧ 0 < exponentOfCoordinates E.m ν ∧
      R.coveredOrder ν ∧ R.coveredFormula G ∧ G.calls = [] ∧ Correction E (some G) ∧
      R.bothEstimatesSel fr h hk p pw B o a 0 (U.history.value (.monomial γ))
        (E.history.value (G.mul (.monomial ν))) ∧
      ∀ {Z : Endpoint source} (V : Segment X I Z), R.continuationSel fr V E pw →
        R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p γ ν G := by
  have other := old.current.choose
  have same := prev.stored.choose
  have hm := h.current.choose.symm
  have test := prev.row.test_inputs prev.power
  have nn := exponent_nonnegative_cast other γ strict.le
  obtain ⟨i, eq⟩ := Segment.reverse_charged nn width
  have member : C.reverseExponents.get i ∈ Factors.inventory J.F J.instructions C.changes :=
    eq.symm ▸ width
  let δ := C.reverseExponents.get i ∘ Fin.cast same.symm
  let ν := δ ∘ Fin.cast hm.symm
  have hold : C.reverseExponents.get i ∘ Fin.cast other = γ := by
    funext l
    simp only [eq, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  have hν : HEq ν γ ∧ 0 < exponentOfCoordinates E.m ν := by
    unfold ν δ
    rw [eq]
    exact cast_order other same hm γ strict
  have hd : o + leafAccuracy B o a ≤ depth := by have := prev.reserve; omega
  obtain ⟨j, count, both⟩ := prev.row.whole_pair calculus prev.inside prev.equation prev.power
    one large paid prev.stored enough hd (prev.ordinary _ _ enough) other i (C.reverse_nonnegative i)
  rw [hold] at both
  obtain ⟨l, idx, value⟩ := prev.stored.monomial_value same i
  obtain rfl : j = l := Fin.ext (count.trans idx.symm)
  obtain ⟨G, _, cost, _, none, _, good, _, _, read⟩ := storedReverse.correction calculus h hm prev.stored
    prev.equation (by omega) same i (moderate.2.2 _ member) (inSpan.old R member)
  have exactValue : EqOn (E.slots j).value (E.history.value (G.mul (.monomial ν)))
      E.field.core.realDomain := by
    intro x hx
    change (E.slots j).value x = E.history.value G x * monomialValue E.field ν x
    rw [value x hx, (read x hx).1, h.monomial_back hm.symm δ x hx]
    exact (div_mul_cancel₀ _ (Real.exp_ne_zero _)).symm
  have final := both.congr_new calculus prev.equation test exactValue
  have marked := ((generatedFactor.old moderate member).reindex same.symm).reindex hm.symm
  refine ⟨ν, G, hν.1, hν.2, marked.covered, cost, none, good, final, ?_⟩
  intro Z V next
  let v : StageWidth E := ⟨ν, hν.2, G⟩
  exact ⟨hν.1, good, relative_width_sel (v := v) calculus prev.equation test prev.inside
    same hm.symm (moderate.2.2 _ member) (low _ member) (good.regular _ hν.2) rfl comparison
    (final.weaken calculus prev.equation test ho le_rfl le_rfl) V next⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.width_correction
