import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonReplay
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TaylorReplay
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.BoundedCoarseAcross
import Hilbert16.CleanRoom.Tools.BoundedCompositeFamily
import Hilbert16.CleanRoom.Tools.BoundedVisibleMode
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.CenterKeepsSlices
import Hilbert16.CleanRoom.Tools.ChartRecursion
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedCharges
import Hilbert16.CleanRoom.Tools.ClosedPromotedChart
import Hilbert16.CleanRoom.Tools.ClosedVisibleMembersAssembly
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FirstTermProof
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.ProjectProof
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionClosedMember
import Hilbert16.CleanRoom.Tools.PromotionFamilyModes
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativeLeafCompletion
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestAlongStages
import Hilbert16.CleanRoom.Tools.RetestPrimitiveSlice
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SimpleThicknessFamily
import Hilbert16.CleanRoom.Tools.ThicknessSelectedEstimate
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.UnitFloorProof
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.ZeroExit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Elimination on charts whose product cuts preserve the original free slices

The three modes share the same chart hypothesis. The projected center, exact
section and bounded prefix transport it to their smaller calls. The coarse
mode reads a family with room and inverse record bounds across the added free
inputs. Source: `05-elimination.tex:618–1036`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}

/-- The simultaneous assertions at a chart whose cuts preserve the free slices
with the original free inputs held at their anchors. -/
def chartAssertionOnSlices (origin : RootCertificate P A) (dim : ℕ) : Prop :=
  ∀ X : Endpoint origin.prepared, X.n = dim → X.history.chain.cutsKeepSlices → ∀ i : Fin (X.d+1),
    ((∀ a, X.samples i a = 0) → ExactChart X i) ∧
    (∀ δ, Visible δ (X.samples i) → VisibleChart X i) ∧
    (∀ δ, FloorNegligible δ (X.samples i) → CoarseFamilyAcross X i δ)

/-- The coarse part of the stored thickness case, after a visible leading monomial has been chosen. -/
def ThicknessOnSlices (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i p δ, 1 < p →
    active X i (.coarse δ) p → X.history.chain.cutsKeepSlices → ∀ Z j l s w θ,
    centerCall X i p (.coarse δ) Z j l s w θ → FloorNegligible θ (Z.samples j) →
    CoarseFamilyAcross Z j θ → inherited (.coarse δ) s θ → FloorNegligible θ w →
    (∀ nz : ¬ (X.slots i).core.tree.array.IsZero, Visible θ (X.leadingSize i nz ∘ s)) →
    (∀ a < X.n, ∀ D : Endpoint origin.prepared, D.n = a → ∀ e f,
      FloorNegligible f (D.samples e) → CoarseOnSlices D e f) → CoarseFamilyAcross X i δ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- At fixed dimension, the elimination terminates by descending in directional order. -/
theorem solve_order_onSlices (given : available origin)
    (arrays : PureSelectedGraphArrays origin.prepared) (solved : SolvedRoomCofinal origin.prepared)
    (compose : VisibleChartComposition origin) (far : UnboundedVisible origin)
    (single : SimpleVisibleChart origin) (thick : ThicknessOnSlices origin)
    (visible : ∀ (X : Endpoint origin.prepared) i r δ, 1 < r → active X i (.visible δ) r → ∀ Z j l s w θ,
      centerCall X i r (.visible δ) Z j l s w θ → FloorNegligible θ (Z.samples j) →
      CoarseFamilyAcross Z j θ → transverse (.visible δ) s w θ → VisibleChart X i)
    (d : ℕ) (smaller : ∀ a < d, chartAssertionOnSlices origin a) (r : ℕ) :
    ∀ X : Endpoint origin.prepared, X.n = d → X.history.chain.cutsKeepSlices → ∀ i mode,
      active X i mode r → chartAnswer origin CoarseFamilyAcross X i mode := by
  classical
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro X dim cuts i mode run
    have low : ∀ a < X.n, chartAssertionOnSlices origin a := dim.symm ▸ smaller
    have coarseBelow (a : ℕ) (ha : a < X.n) (D : Endpoint origin.prepared) (hD : D.n = a)
        (e : Fin (D.d+1)) (f : NumericalWidth) (tiny : FloorNegligible f (D.samples e)) :
        CoarseOnSlices D e f := fun good => (low a ha D hD good e).2.2 f tiny
    by_cases one : r = 1
    · subst r
      cases mode with
      | zeros => exact simple_zero_chart given X i run
      | visible δ => exact single given X i δ run
      | coarse δ => exact simple_thickness_family_across origin arrays given X i δ run cuts
    have high : 1 < r := by have := run.2.1; omega
    by_cases restrict : restrictible X i r mode
    · obtain ⟨hm,_⟩ := id restrict
      subst hm
      exact restriction_exact_chart_with_slices given X i r .zeros high run restrict
        (fun a ha Z dimZ j keep zero => (low a ha Z dimZ (keep cuts) j).1 zero)
    apply Reached.elim (project origin given X i r mode high run restrict)
    rintro Z ⟨j,l,s,w,θ,call⟩
    have previous := low Z.n call.1.1 Z rfl (call.1.cutsKeepSlices cuts) j
    rcases call.2.2 with seen | tiny
    · apply Reached.elim (previous.2.1 θ seen)
      intro I reached
      apply Reached.elim reached
      rintro E ⟨C,q,L,response⟩
      have nz := response.unit.choose
      rcases bounded_or_unbounded C response.regular.1 j l w nz with small | outside
      · by_cases floor : ∃ δ, mode = .coarse δ
        · obtain ⟨δ,rfl⟩ := floor
          exact boundedCoarse_from_coarse_onSlices solved arrays given X i r δ high run Z j l s w θ
            call seen I E C q L response nz small coarseBelow
            (fun p hp D hD e f act good => ih p hp D (hD.trans dim) good e (.coarse f) act) cuts
        · have noFloor : ∀ δ, mode ≠ .coarse δ := fun δ eq => floor ⟨δ,eq⟩
          obtain ⟨B⟩ := boundedChartPlacement solved given X i r mode high run noFloor Z j l s w θ
            call seen I E C q L response nz small
          have good := B.keepsSlices cuts
          refine B.finish_of_answers given compose high run noFloor ?_
            (fun p hp hD e next act => ih p hp B.E (hD.trans dim) good e next act)
          intro less e next ask
          have prior := low B.E.n less B.E rfl good e
          cases next with
          | zeros => exact prior.1 ask
          | visible δ => exact prior.2.1 δ ask
          | coarse δ => exact prior.2.2 δ ask
      · cases mode with
        | zeros => exact (unbounded_response_not_zero high run.1 call seen response.regular.1 response.unit outside).elim
        | visible δ => exact far given X i r δ high run Z j l s w θ call seen I E C q L response nz outside
        | coarse δ =>
          obtain ⟨t,ht,positive,small⟩ :=
            unbounded_response_leading high run.1 call seen response.regular.1 response.unit outside
          exact selectedLeading_onSlices given X i δ t ht positive small cuts
    · have output := previous.2.2 θ tiny
      rcases call.2.1 with direct | ⟨floor,small⟩
      · cases mode with
        | zeros => exact (promote_zeros_impossible (origin := origin) high run call tiny direct).elim
        | visible δ => exact visible X i r δ high run Z j l s w θ call tiny output direct
        | coarse δ =>
          -- The leading monomial is negligible along the selected original hits.
          obtain ⟨t,ht,positive,negligible⟩ := promote_coarse_selection (origin := origin) high run call tiny direct
          exact selectedLeading_onSlices given X i δ t ht positive negligible cuts
      · obtain ⟨δ,hm | hm,hθ⟩ := floor
        · subst mode
          have seen : Visible θ (X.samples i ∘ s) := by
            obtain ⟨N,hN,bound⟩ := Visible.reindex run.1 s call.1.2.1
            refine ⟨N,hN,?_⟩
            rw [hθ]
            exact bound
          exact (seen.not_negligible (thickness_selected_estimate origin given X i r (.visible δ)
            high run Z j l s w θ call tiny small)).elim
        · subst mode
          obtain ⟨nz,_,_,_,_,_⟩ := run.2.2.1
          rcases visible_or_negligible_selection θ (X.leadingSize i nz ∘ s) with
            seen | ⟨u,hu,positive,negligible⟩
          · exact thick given X i r δ high run cuts Z j l s w θ call tiny output
              ⟨δ,Or.inr rfl,hθ⟩ small (fun _ => seen) coarseBelow
          · have strict := call.1.2.1.comp hu
            have pos : 0 < (s ∘ u) 0 := (Nat.zero_le (s 0)).trans_lt (call.1.2.1 positive)
            apply selectedLeading_onSlices given X i δ (s ∘ u) strict pos _ cuts
            intro nz' N
            filter_upwards [negligible N] with a ha
            change ‖X.leadingSize i nz' (s (u a))‖ ≤ δ.value (s (u a)) ^ N
            change ‖X.leadingSize i nz (s (u a))‖ ≤ θ.value (u a) ^ N at ha
            rwa [hθ] at ha

/-- The three simultaneous assertions for the coarse family across the added free inputs. -/
theorem recursion_onSlices (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (recorded : RecordedRetests origin.prepared) (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared) (solved : SolvedRoomCofinal origin.prepared)
    (far : UnboundedVisible origin) (single : SimpleVisibleChart origin) (thick : ThicknessOnSlices origin) :
    ∀ d, chartAssertionOnSlices origin d := by
  classical
  let replay := fun (I J : Endpoint origin.prepared) (p : Retention I.first J) =>
    (retestAlongStages_of_pureSelectedGraphArrays calculus arrays I J p).toRetestAlong
  let given : available origin := ⟨calculus,retests_of_along replay,
    Packages.FormulaPacketClosure.elimination_lift origin calculus,
    Packages.FormulaPacketClosure.elimination_common_domain origin calculus⟩
  have promoted (X : Endpoint origin.prepared) (i : Fin (X.d+1)) (r : ℕ) (δ : NumericalWidth)
      (high : 1 < r) (act : active X i (.visible δ) r) (Z : Endpoint origin.prepared) (j : Fin (Z.d+1))
      (l : ℕ) (s : ℕ → ℕ) (w : ℕ → ℝ) (θ : NumericalWidth)
      (call : centerCall X i r (.visible δ) Z j l s w θ) (tiny : FloorNegligible θ (Z.samples j))
      (coarse : CoarseFamilyAcross Z j θ) (trans : transverse (.visible δ) s w θ) : VisibleChart X i := by
    let Q : PromotionCall origin := ⟨X,i,r,.visible δ,given,high,act,Z,j,l,s,w,θ,call,trans⟩
    exact visible_chart_of_closed_member (closedPromotedLiftNear solved) given high call tiny trans act
      (Q.closed_member_of_coarse_family_across coarse arrays (relativePrimitiveNearLibrary record recorded) replay solved)
  intro d
  induction d using Nat.strong_induction_on with
  | h d low =>
    intro X dim cuts i
    have finish (mode : Mode) (ask : asks X i mode)
        (nz : ¬ (X.slots i).core.tree.array.IsZero) (nonunit : ¬ X.UnitAt i)
        (live : ∀ δ, mode = .coarse δ → ∀ h, ¬ FloorNegligible δ (X.leadingSize i h)) :
        chartAnswer origin CoarseFamilyAcross X i mode := by
      by_cases zero : X.n = 0
      · exact False.elim (nonunit (X.unit_in_dimension_zero i calculus zero nz))
      obtain ⟨r,pos,order⟩ := firstTerm origin.prepared calculus X i nz nonunit
      exact solve_order_onSlices given arrays solved (visibleChartComposition_closed solved) far single thick
        promoted d low r X dim cuts i mode ⟨ask,pos,order,nonunit,live⟩
    refine ⟨fun vanish => ?_,fun δ seen => ?_,fun δ tiny => ?_⟩
    · by_cases zero : (X.slots i).core.tree.array.IsZero
      · exact exactChart_of_zero X i zero
      exact finish .zeros vanish zero (X.no_unit_of_zero i vanish) (by intro δ eq; cases eq)
    · by_cases unit : X.UnitAt i
      · exact visibleChart_of_unit X i unit
      exact finish (.visible δ) seen (X.not_zero_of_visible i seen) unit (by intro δ eq; cases eq)
    · by_cases small : ∀ h, FloorNegligible δ (X.leadingSize i h)
      · have strict : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h
        exact selectedLeading_onSlices given X i δ Nat.succ strict (Nat.succ_pos 0)
          (fun nz => negligible_reindex (small nz) _ strict) cuts
      obtain ⟨nz,live⟩ := not_forall.mp small
      refine finish (.coarse δ) tiny nz
        (fun unit => live (unitFloor origin.prepared X i δ unit tiny nz)) ?_
      intro δ' eq hz
      cases eq
      exact live

/-- The exact zero chart, with the stored thickness case as the remaining coarse producer. -/
theorem exact_zero_of_slice_cases (positive : P.Positive)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests origin.prepared)
    (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared) (solved : SolvedRoomCofinal origin.prepared)
    (far : UnboundedVisible origin) (single : SimpleVisibleChart origin) (thick : ThicknessOnSlices origin) :
    Nonempty (ExactZeroChart P A) := by
  let X := (StageHistory.start (Origin.initial (source := origin.prepared) positive record)).endpoint
  have cuts : X.history.chain.cutsKeepSlices := X.cutsKeepSlices_of_nil rfl
  exact exact_zero_of_chart (origin := origin) positive record
    ((recursion_onSlices record recorded calculus arrays solved far single thick X.n X rfl cuts 0).1 zero)

#print axioms solve_order_onSlices
#print axioms recursion_onSlices
#print axioms exact_zero_of_slice_cases

end Hilbert16.CleanRoom.InductionCases
