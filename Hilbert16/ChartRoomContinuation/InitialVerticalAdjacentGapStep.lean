import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialDependentPairVerticalJets
import Hilbert16.ChartRoomContinuation.InitialFreeAdjacentVerticalJets
import Hilbert16.ChartRoomContinuation.InitialVerticalComparableGap
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # The vertical jet bound for each adjacent logarithm gap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- Each adjacent gap has a vertical jet bound in its own real scale.
The two mixed cases use the real comparability, the two dependent nodes
use their difference row, and the two free nodes use the actual free gap.
Source: `02-flags.tex:366–407,409–492`. -/
theorem initialVerticalAdjacentGap_step_exists {m k : ℕ} {F : FlagSignature m k}
    (V : FlagSequence F) (i : Fin m) (h : i.val + 1 < m) (fraction : Fin m → ℝ)
    (fractionPositive : 0 < fraction i) (fractionLe : fraction i ≤ 1)
    {J K M : ℝ} (realCap : 0 ≤ J) (verticalCap : 0 ≤ K) (backgroundCap : 0 ≤ M) (p q : ℕ) :
    let j : Fin m := ⟨i.val + 1, h⟩
    ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (u : ℝ),
        InitialVerticalJetColumn P D u J M p fraction →
        (∀ l, max 1 floor ≤ P.referenceLog l u) →
        (∀ l s, l < s → max 1 floor ≤ P.referenceLog l u - P.referenceLog s u) →
        let U := initialVerticalSegment P i u
        let L := fun l => initialVerticalLog D l u
        (∀ l, i ≤ l → VJ 2 (K * P.referenceLog l u * plog q (P.referenceLog l u)) (L l) U) →
        (∀ l, i < l → ∀ w ∈ U,
          |(L l w).re - P.referenceLog l u| ≤ 1 / 4 ∧
          |(L l w).im - w * P.rate l u| ≤ 1 / 4 ∧
          ‖deriv (L l) w - Complex.I * (P.rate l u : ℂ)‖ ≤ P.rate l u / 4) →
        VJ 2 (C * (P.referenceLog i u - P.referenceLog j u) *
          plog power (P.referenceLog i u - P.referenceLog j u)) (fun w => L i w - L j w) U := by
  let j : Fin m := ⟨i.val + 1, h⟩
  have after : i < j := Fin.lt_def.mpr (Nat.lt_succ_self _)
  let mixed := (i ∈ Set.range F.freeNode ∧ j ∉ Set.range F.freeNode) ∨
    (i ∉ Set.range F.freeNode ∧ j ∈ Set.range F.freeNode)
  by_cases different : mixed
  · let C := 2 * K * (2 ^ q / fraction i)
    refine ⟨C, 1 / fraction i, q, by dsimp [C]; positivity, ?_⟩
    intro P D u data logs gaps U L jets closeness
    exact initialVerticalGap_jets_of_comparable isOpen_Ioo verticalCap fractionPositive fractionLe
      ((le_max_left _ _).trans (logs j)) ((le_max_right _ _).trans (gaps i j after))
      (data.mixedGap i h different) (data.smooth i i) (data.smooth i j) (jets i le_rfl) (jets j after.le)
  · by_cases left : i ∈ Set.range F.freeNode
    · have right : j ∈ Set.range F.freeNode :=
        Classical.byContradiction fun no => different (Or.inl ⟨left, no⟩)
      obtain ⟨l, li⟩ := left
      obtain ⟨l', lj⟩ := right
      have adjacent : (F.freeNode l').val = (F.freeNode l).val + 1 := by rw [lj, li]
      obtain ⟨C, floor, power, nonnegative, bound⟩ :=
        initialFreeAdjacent_vertical_jets_exists realCap verticalCap p q
      refine ⟨C, floor, power, nonnegative, ?_⟩
      intro P D u data logs gaps U L jets closeness
      have b := (bound P data.rules D l l' adjacent u data.past)
      simp only [li, lj] at b
      exact (b (data.inside _) ((le_max_right _ _).trans (logs _))
        ((le_max_left _ _).trans (gaps _ _ after)) (data.rates _) (data.realGap _ _ after)
        (fun s _ => (le_max_right _ _).trans (logs s)) (fun s _ => data.rates s)
        (fun s _ => data.second s) (data.smooth _) (fun s hs => jets s hs.le) closeness).2
    · have right : j ∉ Set.range F.freeNode := fun yes => different (Or.inr ⟨left, yes⟩)
      obtain ⟨C, floor, power, nonnegative, bound⟩ :=
        initialDependent_pair_vertical_jets_exists V after left right verticalCap backgroundCap q 2
      refine ⟨C, floor, power, nonnegative, ?_⟩
      intro P D u data logs gaps U L jets closeness
      refine bound P u data.past (fun l _ => (le_max_right _ _).trans (logs l))
        (fun l s _ ls => (le_max_right _ _).trans (gaps l s ls)) (fun l _ => data.rates l)
        (fun l s _ ls => data.ordered l s ls) ((le_max_right _ _).trans (gaps i j after))
        data.backgroundValue data.backgroundRate isOpen_Ioo L
        (fun l w => D.background ((u : ℂ) + Complex.I * w) l) (data.smooth i)
        (data.backgroundSmooth i) (fun l hl => jets l hl.le) ?_ (data.backgroundJets i)
        (data.dependency i i left) (data.dependency i j right)
      intro l later w hw
      have upper := (abs_le.mp (closeness l later w hw).1).2
      linarith only [upper]

#print axioms initialVerticalAdjacentGap_step_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
