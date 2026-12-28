import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.ConstructionLimits
import Hilbert16.FlagPaths.ConstructionPackage
import Hilbert16.FlagPaths.RealGood
/-!
# The path-construction package

Source: 02-flags.tex:288–350.
-/

noncomputable section

namespace Hilbert16.FlagPaths

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The explicit flag paths: the node data at the good indices of a tail. -/
def explicitFlagPaths (A : FlagSequence F) (hA : Saturated A) (hm : 0 < m) (B : ℝ)
    (hB : 0 ≤ B) : ExplicitFlagPaths A B := by
  classical
  set s : Fin m := ⟨m - 1, by omega⟩
  have hs : s.val + 1 = m := by simp only [s]; omega
  have hex := eventually_atTop.1 (eventually_goodIndex hA B s)
  let q₀ := Classical.choose hex
  have hq₀ : ∀ b, q₀ ≤ b → GoodIndex A s b := Classical.choose_spec hex
  have hr : ∀ q, GoodIndex A s (q + q₀) := fun q => hq₀ _ (by omega)
  exact {
    subsequence := fun q => q + q₀
    strictMono := fun a b h => by simpa using h
    smallest := s
    smallest_last := hs
    path := fun q => freePathAt hB hs (q + q₀) (hr q)
    backstep := fun q => by
      show anchorAt A s (q + q₀) - B - 1 < anchorAt A s (q + q₀) - B
      linarith
    anchor_parameter := fun q => rfl
    anchors_diverge := (tendsto_anchorAt s).comp (tendsto_add_atTop_nat q₀)
    through_anchor := fun q i => nd_anchor (hr q) hs i
    background_constant := fun q u => rfl
    dependent_uncapped := fun q i hi => uAnchor_dep hi
    tuning := fun q l => (nd A B s (q + q₀) (F.freeNode l)).τ
    tuning_zero := fun l => by
      by_cases h : F.freeNode l ∈ Set.range F.freeNode ∧ ∃ hlt : (F.freeNode l).val + 1 < m,
          succNode (F.freeNode l) hlt ∈ Set.range F.freeNode ∧
            ∃ d c, CapOwner A (F.freeNode l) d c
      · obtain ⟨hfree, hlt, hn, hc⟩ := h
        exact (tendsto_tau hA B s hfree hlt hn hc).comp (tendsto_add_atTop_nat q₀)
      · simp only [tau_of_not_capped h]
        exact tendsto_const_nhds
    rules := fun q l => rule_at hB hs (hr q) l }

theorem exists_explicitFlagPaths (A : FlagSequence F) (hA : Saturated A) (hm : 0 < m) (B : ℝ)
    (hB : 0 ≤ B) : Nonempty (ExplicitFlagPaths A B) :=
  ⟨explicitFlagPaths A hA hm B hB⟩

/-- The explicit paths are defined on the whole half-plane right of their start. -/
theorem explicitFlagPaths_domain (A : FlagSequence F) (hA : Saturated A) (hm : 0 < m) (B : ℝ)
    (hB : 0 ≤ B) (q : ℕ) :
    ((explicitFlagPaths A hA hm B hB).path q).domain =
      {z | ((explicitFlagPaths A hA hm B hB).path q).start < z.re} := by
  unfold explicitFlagPaths
  exact pathDomain_eq _ _ _ _ _

end Hilbert16.FlagPaths

namespace Hilbert16.Blueprint.Packages

theorem flag_path_construction_proof {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : Saturated A) (hm : 0 < m) (B : ℝ) (hB : 0 ≤ B) :
    Nonempty (ExplicitFlagPaths A B) :=
  Hilbert16.FlagPaths.exists_explicitFlagPaths A hA hm B hB

#print axioms Hilbert16.Blueprint.Packages.flag_path_construction_proof

end Hilbert16.Blueprint.Packages
