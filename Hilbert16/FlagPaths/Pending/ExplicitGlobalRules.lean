import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.ConstructionLimits
import Hilbert16.FlagPaths.ConstructionPackage
import Hilbert16.FlagPaths.PathConstruction
import Hilbert16.FlagPaths.Pending.GlobalRuleAt
/-! # Global free rules of the selected explicit path family -/

noncomputable section

namespace Hilbert16.FlagPaths

open Hilbert16.Blueprint

/- Source: 02-flags.tex:288–336,429–487.
Unfold ExplicitFlagPaths.GlobalRules and explicitFlagPaths, keeping its chosen
same good-index tail. Apply global_rule_at at index q+q0 with the same GoodIndex
certificate used by the constructor. The path, tuning and subsequence fields
reduce to those same arguments; do not choose a new family or a new tail. -/
theorem explicitFlagPaths_globalRules {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : Saturated A) (hm : 0 < m) (B : ℝ) (hB : 0 ≤ B) :
    ExplicitFlagPaths.GlobalRules (explicitFlagPaths A hA hm B hB) := by
  classical
  let s : Fin m := ⟨m - 1, by omega⟩
  have hs : s.val + 1 = m := by dsimp [s]; omega
  have hex := Filter.eventually_atTop.1 (eventually_goodIndex hA B s)
  let q₀ := Classical.choose hex
  have hq₀ : ∀ b, q₀ ≤ b → GoodIndex A s b := Classical.choose_spec hex
  have hr : ∀ q, GoodIndex A s (q + q₀) := fun q => hq₀ _ (by omega)
  unfold ExplicitFlagPaths.GlobalRules explicitFlagPaths
  dsimp only
  intro q l
  exact global_rule_at A B s hB hs (q + q₀) (hr q) l

end Hilbert16.FlagPaths
