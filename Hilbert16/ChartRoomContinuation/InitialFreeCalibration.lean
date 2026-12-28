import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
/-! # The cap test on a continued free path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint
open scoped Topology

/-- The same free formulas and tunings certify the path after completing its
real references. The cap inequalities can be witnessed at one sufficiently
late real point. Source: `02-flags.tex:288–336,429–487`. -/
theorem followsFreeRules_of_retained_free_formulas {m k : ℕ} {F : FlagSignature m k}
    (P Q : FreePath F) (rules : FollowsFreeRules P) (freeLog : Q.freeLog = P.freeLog)
    (anchor : Q.anchor = P.anchor)
    (uncapped : ∀ l, Q.uncappedAnchor (F.freeNode l) = P.uncappedAnchor (F.freeNode l))
    (diverges : ∀ l, Tendsto (Q.referenceLog (F.freeNode l)) atTop atTop) : FollowsFreeRules Q := by
  obtain ⟨seq, q, _, tuning, rule⟩ := rules
  have caps : ∀ᶠ u in atTop, ∀ l child : Fin k, 0 < tuning l →
      Real.rpow (Q.scale (F.freeNode child) u) (-(1 / 4 : ℝ)) ≤ tuning l := by
    apply eventually_all.2
    intro l
    apply eventually_all.2
    intro child
    by_cases positive : 0 < tuning l
    · have power : Tendsto (fun s : ℝ => Real.rpow s (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      have scale : Tendsto (Q.scale (F.freeNode child)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (diverges child)
      filter_upwards [(power.comp scale).eventually (gt_mem_nhds positive)] with u h
      exact fun _ => h.le
    · exact Eventually.of_forall fun _ h => (positive h).elim
  obtain ⟨U, late⟩ := eventually_atTop.mp caps
  refine ⟨seq, q, Q.anchor - U, tuning, fun l => ?_⟩
  have nodeRule := rule l
  unfold GlobalFreeNodeRule at nodeRule ⊢
  rcases nodeRule with last | ⟨next, adjacent, cases⟩ | tower
  · apply Or.inl
    simpa only [freeLog, uncapped] using last
  · refine Or.inr (Or.inl ⟨next, adjacent, ?_⟩)
    rcases cases with ordinary | ⟨owner, child, owns, positive, gap, _, none, gapPositive, xPositive, formula⟩
    · apply Or.inl
      simpa only [freeLog, anchor, uncapped] using ordinary
    · refine Or.inr ⟨owner, child, owns, positive, gap, ?_, ?_, gapPositive, xPositive, ?_⟩
      · rw [sub_sub_cancel]
        exact late U le_rfl l child positive
      · simpa only [uncapped] using none
      · simpa only [freeLog, anchor] using formula
  · apply Or.inr
    apply Or.inr
    simpa only [freeLog, anchor, uncapped] using tower

#print axioms followsFreeRules_of_retained_free_formulas

end Hilbert16.FramePolynomial.ChartRoomAssembly
