import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.ChartRoomContinuation.InitialBoundaryLinkBounds
import Hilbert16.ChartRoomContinuation.InitialFreeBoundaryGap
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.Rules
/-! # Uniform estimates for the free-to-dependent boundary rule -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The boundary estimates hold uniformly above common floors for the
reference logarithms and gaps. All two-sided links follow from the triangular
identity with bounded backgrounds. Source `02-flags.tex:323–336,793–829`. -/
theorem initialPath_boundary_supply_exists {m k : ℕ} (F : FlagSignature m k)
    (M C : ℝ) (backgroundCap : 0 ≤ M) (rateCap : 0 ≤ C) (p : ℕ) :
    ∃ floor : ℝ, ∀ (P : FreePath F), FollowsFreeRules P → ∀ u, P.start < u →
      (∀ j, floor ≤ P.referenceLog j u ∧ 1 ≤ P.referenceLog j u) →
      (∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u) →
      (∀ j, |P.referenceBackground u j| ≤ M) →
      (∀ j, 1 ≤ P.rate j u ∧ P.referenceLog j u / 2 ≤ P.rate j u ∧
        |P.rate j u| ≤ C * P.referenceLog j u * plog p (P.referenceLog j u)) →
      (∀ j, u - P.anchor ≤ P.referenceLog j u) →
      ∀ (l : Fin k) (j : Fin m), j.val = (F.freeNode l).val + 1 → j ∉ Set.range F.freeNode →
        (P.rate (F.freeNode l) u - P.rate j u) /
          (P.referenceLog (F.freeNode l) u - P.referenceLog j u) ≤ 2 * P.rate j u ∧
        Real.log (1 + (P.referenceLog (F.freeNode l) u - P.referenceLog j u)) ≤
          P.enteringExceptional j + (1 + Real.log 2) * P.referenceLog j u := by
  obtain ⟨a, b, linkFloor, aPositive, bNonnegative, linkBound⟩ :=
    initialPath_leading_link_bounds_exists F M backgroundCap
  choose boundaryFloor boundaryBound using fun n : Fin m =>
    initialPath_boundary_gap_exists (F := F) aPositive bNonnegative rateCap p n.val
  obtain ⟨bound, allFloors⟩ := eventually_atTop.mp
    (eventually_all.mpr fun n : Fin m => eventually_ge_atTop (boundaryFloor n))
  refine ⟨max linkFloor bound, ?_⟩
  intro P rules u late references gaps backgrounds rates clock l j adjacent dependent
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  obtain ⟨length, chain, terminal, boundary⟩ := rule_boundary
    (GlobalFreeNodeRule.on_domain A q P B tuning l (rule l)) adjacent dependent
  have lengthPositive := boundary.length_pos
  obtain ⟨n, lengthEq⟩ := Nat.exists_eq_succ_of_ne_zero lengthPositive.ne'
  subst length
  have order : StrictMono chain := Fin.strictMono_iff_lt_succ.mpr fun r => (boundary.links r).2.1
  have lengthBound : n + 1 + 1 ≤ m := by
    simpa using Fintype.card_le_of_injective chain order.injective
  let idx : Fin m := ⟨n, by omega⟩
  have floorReady : boundaryFloor idx ≤ P.referenceLog (F.freeNode terminal) u :=
    allFloors _ ((le_max_right _ _).trans (references _).1) idx
  have links (r : Fin (n + 1)) := linkBound P u late
    (fun s => (le_max_left _ _).trans (references s).1)
    (fun i j order => (le_max_left _ _).trans (gaps i j order)) backgrounds
    (chain r.castSucc) (chain r.succ) (boundary.links r)
  exact boundaryBound idx boundary adjacent late floorReady (references _).2 (references j).2
    (rates j).1 (rates j).2.1 (clock j) (rates _).2.2 links

#print axioms initialPath_boundary_supply_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
