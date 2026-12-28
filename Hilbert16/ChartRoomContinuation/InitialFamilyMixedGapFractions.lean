import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialFamilyDependentFreeGapComparison
import Hilbert16.ChartRoomContinuation.InitialMixedGapComparison
/-! # Common reference fractions for both mixed adjacent gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint

/-- The gap dominates a positive fraction of its left logarithm at either
kind of mixed transition. The fractions, real threshold and reference
floor are fixed for the family.
Source: `02-flags.tex:323–336,419–424,470–492` and `04-calculus.tex:46–57`. -/
theorem initialFamily_mixed_gap_fractions_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    (M : ℝ) (backgroundCap : 0 ≤ M) :
    ∃ (floor U : ℝ) (fraction : Fin m → ℝ), (∀ d, 0 < fraction d ∧ fraction d ≤ 1) ∧
      ∀ (i : ι) (P : FreePath F) (u : ℝ), U ≤ u → P.start < u →
      (A.test i).workingAnchor - R.backstep < u → P.freeLog = (A.test i).path.freeLog →
      FollowsFreeRules P →
      (∀ l, floor ≤ P.referenceLog l u) →
      (∀ l s, l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
      (∀ l, P.referenceLog l u / 2 ≤ P.rate l u) →
      (∀ l s, l ≤ s → P.rate s u ≤ P.rate l u) →
      (∀ l, |P.referenceBackground u l| ≤ M) →
      (∀ l, |deriv (fun v => P.referenceBackground v l) u| ≤ M) →
      ∀ (d : Fin m) (h : d.val + 1 < m), let e : Fin m := ⟨d.val + 1, h⟩
        ((d ∈ Set.range F.freeNode ∧ e ∉ Set.range F.freeNode) ∨
          (d ∉ Set.range F.freeNode ∧ e ∈ Set.range F.freeNode)) →
        fraction d * P.referenceLog d u ≤ P.referenceLog d u - P.referenceLog e u := by
  obtain ⟨freeFloor, freeBound⟩ := initialFreeDependent_gap_comparison_exists F M backgroundCap
  obtain ⟨dependentFloor, U, dependentFraction, dependentPositive, dependentBound⟩ :=
    initialFamily_dependentFree_gap_comparison_exists A saturated M backgroundCap
  let floor := max 1 (max freeFloor dependentFloor)
  let fraction (d : Fin m) := if d ∈ Set.range F.freeNode then 1 / 2 else dependentFraction d
  have one : 1 ≤ floor := le_max_left _ _
  have freeLe : freeFloor ≤ floor := (le_max_left _ _).trans (le_max_right _ _)
  have dependentLe : dependentFloor ≤ floor := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨floor, U, fraction, ?_, ?_⟩
  · intro d
    by_cases h : d ∈ Set.range F.freeNode
    · simp only [fraction, if_pos h]
      norm_num
    · simpa only [fraction, if_neg h] using dependentPositive d
  · intro i P u late pathLate cut same rules logs gaps rates ordered background slope d h e mixed
    rcases mixed with ⟨free, dependent⟩ | ⟨dependent, free⟩
    · rw [show fraction d = 1 / 2 by simp only [fraction, if_pos free]]
      obtain ⟨l, rfl⟩ := free
      exact freeBound P rules u pathLate l e rfl dependent (fun s _ => freeLe.trans (logs s))
        (fun s t _ lt => freeLe.trans (gaps s t lt)) (fun s _ => background s) (one.trans (logs e))
    · rw [show fraction d = dependentFraction d by simp only [fraction, if_neg dependent]]
      exact dependentBound i P u late pathLate cut same d h dependent free
        (fun s _ => dependentLe.trans (logs s)) (fun s t _ lt => dependentLe.trans (gaps s t lt))
        (fun s _ => rates s) (fun s t _ le => ordered s t le) (background d) (slope d)

#print axioms initialFamily_mixed_gap_fractions_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
