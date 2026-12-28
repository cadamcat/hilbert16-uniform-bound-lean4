import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.CapChain
import Hilbert16.CleanRoom.CapRate
import Hilbert16.CleanRoom.CapSingle
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionLimits
import Hilbert16.FlagPaths.ConstructionPackage
import Hilbert16.FlagPaths.PathConstruction
/-! # The common cap estimate on the selected explicit paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cap

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}

variable (sat : Saturated A) (hm : 0 < m) (hB : 0 ≤ B)

/-- On every selected member, including those before the
tuning has become small, the free clocks dominate the
smallest clock along the nonnegative part of the ray.
Source: `02-flags.tex:288–350,470–487`. -/
theorem explicit_lower (q : ℕ) {j : Fin m} (free : j ∈ Set.range F.freeNode) (u : ℝ) :
    let P := (explicitFlagPaths A sat hm B hB).path q
    Real.exp u ≤ P.referenceLog j u ∧ (0 ≤ u → 1 ≤ P.rate j u) := by
  suffices ∀ (s : Fin m) (last : s.val + 1 = m) (r : ℕ) (hr : GoodIndex A s r),
      let P := freePathAt hB last r hr
      Real.exp u ≤ P.referenceLog j u ∧ (0 ≤ u → 1 ≤ P.rate j u) by
    unfold explicitFlagPaths
    apply this
    exact (eventually_atTop.mp (eventually_goodIndex sat B ⟨m - 1,by omega⟩)).choose_spec _
      (Nat.le_add_left _ q)
  intro s last r hr
  exact ⟨nd_exp_le hr j free u,fun hu => node_rate hr hu j free⟩

/-- The selected explicit family satisfies the two simultaneous
bounds. The threshold is chosen before the member and is valid
on the entire part of the ray inside its original path domain.
Source: `02-flags.tex:288–322,470–487`. -/
theorem explicit_sum {d e : Fin m} {c : Fin k} (next : e.val = d.val + 1)
    (free : e ∈ Set.range F.freeNode) (lt : e < F.freeNode c)
    (lead : LeadingChild F d (F.freeNode c)) :
    estimate (c := c) (explicitFlagPaths A sat hm B hB) e (F.freeNode c) :=
  chain sat next free lead
    (fun q u => (explicit_lower sat hm hB q ⟨c,rfl⟩ u).1)
    (fun q u => (explicit_lower sat hm hB q ⟨c,rfl⟩ u).2) e (Fin.lt_def.mpr (by omega)) lt.le

#print axioms explicit_lower
#print axioms explicit_sum

end Hilbert16.CleanRoom.Cap
