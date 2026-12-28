import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialMixedGapComparison
import Hilbert16.ChartRoomContinuation.InitialSaturatedCapTransfer
/-! # Common gap comparisons at dependent-to-free transitions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint

/-- After a common forward threshold, retaining the original free logarithms
preserves the cap comparisons needed to bound the left logarithm by a
multiple of its gap to the free successor. Source: `02-flags.tex:419–424,470–492` and `04-calculus.tex:46–57`. -/
theorem initialFamily_dependentFree_gap_comparison_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    (M : ℝ) (backgroundCap : 0 ≤ M) :
    ∃ (floor U : ℝ) (fraction : Fin m → ℝ), (∀ d, 0 < fraction d ∧ fraction d ≤ 1) ∧
      ∀ (i : ι) (P : FreePath F) (u : ℝ), U ≤ u → P.start < u →
      (A.test i).workingAnchor - R.backstep < u → P.freeLog = (A.test i).path.freeLog →
      ∀ (d : Fin m) (h : d.val + 1 < m), let e : Fin m := ⟨d.val + 1, h⟩
        d ∉ Set.range F.freeNode → e ∈ Set.range F.freeNode →
        (∀ l, d < l → floor ≤ P.referenceLog l u) →
        (∀ l s, d < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        (∀ l, d < l → P.referenceLog l u / 2 ≤ P.rate l u) →
        (∀ l s, d < l → l ≤ s → P.rate s u ≤ P.rate l u) →
        |P.referenceBackground u d| ≤ M → |deriv (fun v => P.referenceBackground v d) u| ≤ M →
        fraction d * P.referenceLog d u ≤ P.referenceLog d u - P.referenceLog e u := by
  have thresholds (d : Fin m) : ∃ (floor η fraction : ℝ), 0 < η ∧ 0 < fraction ∧ fraction ≤ 1 ∧
      ∀ (h : d.val + 1 < m), d ∉ Set.range F.freeNode →
        ∃ lead, LeadingChild F d lead ∧ ∀ (P : FreePath F) (u : ℝ), P.start < u →
          (∀ l, d < l → floor ≤ P.referenceLog l u) →
          (∀ l s, d < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
          (∀ l, d < l → P.referenceLog l u / 2 ≤ P.rate l u) →
          (∀ l s, d < l → l ≤ s → P.rate s u ≤ P.rate l u) →
          |P.referenceBackground u d| ≤ M → |deriv (fun v => P.referenceBackground v d) u| ≤ M →
          P.referenceLog ⟨d.val + 1, h⟩ u - P.referenceLog lead u ≤ η * P.scale lead u →
          P.rate ⟨d.val + 1, h⟩ u - P.rate lead u ≤ η * P.scale lead u * P.rate lead u →
          fraction * P.referenceLog d u ≤ P.referenceLog d u - P.referenceLog ⟨d.val + 1, h⟩ u := by
    by_cases next : d.val + 1 < m
    · by_cases dependent : d ∉ Set.range F.freeNode
      · obtain ⟨lead, order, positive, before⟩ := F.leading d dependent
        have child : LeadingChild F d lead := ⟨dependent, order, positive, before⟩
        have successor : d < (⟨d.val + 1, next⟩ : Fin m) := Fin.lt_def.mpr (Nat.lt_succ_self d.val)
        obtain ⟨floor, η, fraction, ηPositive, fractionPositive, fractionLe, estimate⟩ :=
          initialDependentFree_gap_comparison_exists child successor M backgroundCap
        exact ⟨floor, η, fraction, ηPositive, fractionPositive, fractionLe,
          fun _ _ => ⟨lead, child, estimate⟩⟩
      · exact ⟨0, 1, 1, zero_lt_one, zero_lt_one, le_rfl, fun _ impossible => (dependent impossible).elim⟩
    · exact ⟨0, 1, 1, zero_lt_one, zero_lt_one, le_rfl, fun impossible => (next impossible).elim⟩
  choose floor η fraction ηPositive fractionPositive fractionLe bound using thresholds
  obtain ⟨uniform, floors⟩ := eventually_atTop.mp
    (eventually_all.mpr fun d : Fin m => eventually_ge_atTop (floor d))
  obtain ⟨U, cap⟩ := initialFamily_cap_transfer_exists A saturated η ηPositive
  refine ⟨uniform, U, fraction, fun d => ⟨fractionPositive d, fractionLe d⟩, ?_⟩
  intro i P u late pathLate oldCut freeLog d h e dependent free logs gaps rates ordered bg bgRate
  obtain ⟨lead, child, estimate⟩ := bound d h dependent
  obtain ⟨capValue, capRate⟩ := cap i P u late pathLate oldCut freeLog d h lead free child
  have uniformFloor := floors uniform le_rfl d
  exact estimate P u pathLate (fun l later => uniformFloor.trans (logs l later))
    (fun l s later order => uniformFloor.trans (gaps l s later order)) rates ordered bg bgRate
    capValue capRate

#print axioms initialFamily_dependentFree_gap_comparison_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
