import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialDependentFreeLogFloor
import Hilbert16.ChartRoomContinuation.InitialSaturatedCapTransfer
/-! # Common lower bounds at dependent-to-free transitions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint

/-- The original family's cap controls give one real threshold and one log
floor for all its dependent-to-free transitions after the prescribed cut.
Source: `02-flags.tex:419–424,470–492` and `04-calculus.tex:46–57`. -/
theorem initialFamily_dependentFree_log_floor_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    (M target : ℝ) :
    ∃ (floor U : ℝ), ∀ (i : ι) (P : FreePath F) (u : ℝ), U ≤ u → P.start < u →
      (A.test i).workingAnchor - R.backstep < u → P.freeLog = (A.test i).path.freeLog →
      ∀ (d : Fin m) (h : d.val + 1 < m), let e : Fin m := ⟨d.val + 1, h⟩
        d ∉ Set.range F.freeNode → e ∈ Set.range F.freeNode →
        (∀ l, d < l → floor ≤ P.referenceLog l u) →
        (∀ l s, d < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        |P.referenceBackground u d| ≤ M → target ≤ P.referenceLog d u - P.referenceLog e u := by
  have thresholds (d : Fin m) : ∃ (floor η : ℝ), 0 < η ∧
      ∀ (h : d.val + 1 < m), d ∉ Set.range F.freeNode →
        ∃ lead, LeadingChild F d lead ∧ ∀ (P : FreePath F) (u : ℝ), P.start < u →
          (∀ l, d < l → floor ≤ P.referenceLog l u) →
          (∀ l s, d < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
          |P.referenceBackground u d| ≤ M →
          P.referenceLog ⟨d.val + 1, h⟩ u - P.referenceLog lead u ≤ η * P.scale lead u →
          target ≤ P.referenceLog d u - P.referenceLog ⟨d.val + 1, h⟩ u := by
    by_cases next : d.val + 1 < m
    · by_cases dependent : d ∉ Set.range F.freeNode
      · obtain ⟨lead, order, positive, before⟩ := F.leading d dependent
        have child : LeadingChild F d lead := ⟨dependent, order, positive, before⟩
        obtain ⟨floor, η, ηPositive, estimate⟩ :=
          initialDependentFree_log_floor_exists (j := ⟨d.val + 1, next⟩) child M target
        exact ⟨floor, η, ηPositive, fun _ _ => ⟨lead, child, estimate⟩⟩
      · exact ⟨0, 1, zero_lt_one, fun _ impossible => (dependent impossible).elim⟩
    · exact ⟨0, 1, zero_lt_one, fun impossible => (next impossible).elim⟩
  choose floor η ηPositive bound using thresholds
  obtain ⟨uniform, floors⟩ := eventually_atTop.mp
    (eventually_all.mpr fun d : Fin m => eventually_ge_atTop (floor d))
  obtain ⟨U, cap⟩ := initialFamily_cap_transfer_exists A saturated η ηPositive
  refine ⟨uniform, U, ?_⟩
  intro i P u late pathLate oldCut freeLog d h e dependent free logs gaps bg
  obtain ⟨lead, child, estimate⟩ := bound d h dependent
  have leadCap := (cap i P u late pathLate oldCut freeLog d h lead free child).1
  have uniformFloor := floors uniform le_rfl d
  exact estimate P u pathLate (fun l later => uniformFloor.trans (logs l later))
    (fun l s later order => uniformFloor.trans (gaps l s later order)) bg leadCap

#print axioms initialFamily_dependentFree_log_floor_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
