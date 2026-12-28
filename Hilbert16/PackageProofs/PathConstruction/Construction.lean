import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.PathConstruction.Construction.Basics
import Hilbert16.PackageProofs.PathConstruction.Construction.ComplexProperties
import Hilbert16.PackageProofs.PathConstruction.Construction.Limits
import Hilbert16.PackageProofs.PathConstruction.Construction.NodeData
import Hilbert16.PackageProofs.PathConstruction.Construction.PathData
import Hilbert16.PackageProofs.PathConstruction.Construction.RealProperties
noncomputable section

namespace Hilbert16.PackageProofs.PathConstruction

open Hilbert16.Blueprint Set Filter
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


/-- Explicit capped and uncapped free paths pass through a subsequence of
anchors and remain independent of all later ordinary tests.
Source: 02-flags.tex:288–350. -/
theorem flag_path_construction_proof {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : Saturated A) (hm : 0 < m) (B : ℝ) (hB : 0 ≤ B) :
    Nonempty (ExplicitFlagPaths A B) :=
  exists_explicitFlagPaths A hA hm B hB

end Hilbert16.PackageProofs.PathConstruction
