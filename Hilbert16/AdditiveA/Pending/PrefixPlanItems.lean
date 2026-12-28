import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
/-! # Items of the additive plans -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OrdinaryPacketPackages

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A terminal domain use of the initial plan, outside the request, is a fixed use of every
plan or a window child below the budget of one of the request's transitions. -/
private theorem items_window_of_newUse {Tag : Type} (C : PacketCore Tag F n b)
    (Q : PacketRequest m n k b) (u : PacketDomainUse m)
    (hu : u ∈ (buildInitialPlan_local C Q).working.domainUses)
    (hnu : u ∉ Q.domainUses) (hterm : u.label.1 = Fin.last m) :
    (∀ L, u ∈ (buildInitialPlan_local C L).working.domainUses) ∨
    ∃ t ∈ Q.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
      ((t.sign = u.sign ∧
          a ∈ C.tree.children u.sign t.band t.prefixValues ∧
          u.label = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m,
          a ∈ (C.backgroundAtlas l).tree.children u.sign j 0 ∧
          u.label = PacketLabel.child j 0 a) := by
  rcases terminalSourceUse_cases C Q hu hterm with hR | fixed | ⟨t, ht, c, hc, rfl⟩ |
      ⟨t, ht, l, sign, j, _, c, hc, rfl⟩
  · exact absurd hR hnu
  · exact Or.inl (fixedZeroTerminalUse_planned C fixed)
  · rcases ((sourcePrefixTruncation_local C.tree t.sign t.band t.prefixValues
      t.budget).exact_terms c).mp hc with ⟨hchild, hlt⟩
    exact Or.inr ⟨t, ht, c, hlt, Or.inl ⟨rfl, hchild, rfl⟩⟩
  · rcases ((sourcePrefixTruncation_local (C.backgroundAtlas l).tree sign j 0
      t.budget).exact_terms c).mp hc with ⟨hchild, hlt⟩
    exact Or.inr ⟨t, ht, c, hlt, Or.inr ⟨j, l, hchild, rfl⟩⟩

/-- An additive prefix chart plan preserves the listed terminal labels and reads each added
terminal use on the fringe of one of the request's transitions.
Source: 04-calculus.tex:34–39,147–158; 03-separation.tex:91–112. -/
theorem additivePrefixPlan_items (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (pd : AdditivePrefixData F n b) (R : PacketRequest m n k b) :
    (∀ t ∈ (additivePrefixPlan hmodel X G word pd R).working.transitions, t ∈ R.transitions) ∧
    (∀ x ∈ (additivePrefixPlan hmodel X G word pd R).working.labels, x ∉ R.labels →
      x.2.1 = Fin.last m →
      (∀ u ∈ R.domainUses, (u.sign, u.label) ≠ x) →
      ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
        ((t.sign = x.1 ∧
            a ∈ ((additivePrefixJet hmodel X G word pd).toCore
              (additiveMap_nodes_pos hmodel G)).tree.children x.1 t.band t.prefixValues ∧
            x.2 = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m,
            a ∈ (((additivePrefixJet hmodel X G word pd).toCore
              (additiveMap_nodes_pos hmodel G)).backgroundAtlas l).tree.children x.1 j 0 ∧
            x.2 = PacketLabel.child j 0 a)) ∧
    (∀ u ∈ (additivePrefixPlan hmodel X G word pd R).working.domainUses, u ∉ R.domainUses →
      u.label.1 = Fin.last m →
      (∀ L, u ∈ (additivePrefixPlan hmodel X G word pd L).working.domainUses) ∨
      ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
        ((t.sign = u.sign ∧
            a ∈ ((additivePrefixJet hmodel X G word pd).toCore
              (additiveMap_nodes_pos hmodel G)).tree.children u.sign t.band t.prefixValues ∧
            u.label = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m,
            a ∈ (((additivePrefixJet hmodel X G word pd).toCore
              (additiveMap_nodes_pos hmodel G)).backgroundAtlas l).tree.children u.sign j 0 ∧
            u.label = PacketLabel.child j 0 a)) := by
  let C := (additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)
  have hTrans : (additivePrefixPlan hmodel X G word pd R).working.transitions = R.transitions := rfl
  have hUses : (additivePrefixPlan hmodel X G word pd R).working.domainUses =
      (buildInitialPlan_local C R).working.domainUses := rfl
  have hLabels : (additivePrefixPlan hmodel X G word pd R).working.labels =
      (buildInitialPlan_local C R).working.labels := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rwa [hTrans] at ht
  · intro x hx hnot hlast _
    rw [hLabels] at hx
    exact (hnot ((buildInitialSourcePlan_terminalLabel_iff C R hlast).mp hx)).elim
  · intro u hu hnu hlast
    rw [hUses] at hu
    exact items_window_of_newUse C R u hu hnu hlast

end Hilbert16.AdditiveA

#print axioms Hilbert16.AdditiveA.additivePrefixPlan_items
