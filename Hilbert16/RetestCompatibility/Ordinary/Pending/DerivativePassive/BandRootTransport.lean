import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Tails
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandBounds
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandEvaluation
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandTransitions
/-! # Band-root estimates with replacement coefficient tails -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
    {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD₀ BD₁ : BandData C D i hi π root} {BA₀ : BandAtlas BD₀} {BA₁ : BandAtlas BD₁}

/-- Only level `i` labels occur in the band part of a request. -/
theorem bandPart_label_le (R : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m)
    (hα : (sign, α) ∈ (bandPart i π R).labels) : α.1.val ≤ i.val + 1 := by
  have h : α.1.val = i.val := by simpa using (Finset.mem_filter.mp hα).2
  omega

/-- Every band-part domain use names a label of level `i`. -/
theorem bandPart_use_le (R : PacketRequest m n k b) (u : PacketDomainUse m)
    (hu : u ∈ (bandPart i π R).domainUses) : u.label.1.val ≤ i.val + 1 := by
  have h : u.label.1.val = i.val := by simpa using (List.mem_filter.mp hu).2
  omega

/-- Every transition of the band part is at the owning band. -/
theorem bandPart_transition_band (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (bandPart i π R).transitions) : t.band = i := by
  simpa using (List.mem_filter.mp ht).2

/-- Keep the original evaluation jets on the current band and its child level. -/
def bandRootEvaluation (Q : BandRootEstimates BA₀)
    (hraw : ∀ sign (α : PacketLabel m), α.1.val ≤ i.val + 1 →
      BA₁.atlas.raw sign α = BA₀.atlas.raw sign α)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R)
    (W : PacketRequest m n k b) (hW : (Q.demand R hR).Refines W)
    (T : PacketTest F n b W) (E : PacketEvaluation C T) :
    TailEvalOn (bandPart i π R) BA₁.atlas E :=
  bandEvalTransport (i.val + 1) (Q.evaluate R hR W hW T E) hraw
    (bandPart_label_le R) (bandPart_use_le R)

/-- The estimates of one band can be reused after replacing its coefficient
tails, provided the parent and immediate child functions and the current
child sets are unchanged. Later arrays and later raw functions may differ. -/
def bandRootEstimatesTransport (Q : BandRootEstimates BA₀)
    (hraw : ∀ sign (α : PacketLabel m), α.1.val ≤ i.val + 1 →
      BA₁.atlas.raw sign α = BA₀.atlas.raw sign α)
    (hchildren : ∀ sign (j : Fin m) (α : Space j.val), j = i →
      BA₁.atlas.tree.children sign j α = BA₀.atlas.tree.children sign j α) :
    BandRootEstimates BA₁ where
  demand := Q.demand
  demand_root := Q.demand_root
  demand_guarded := Q.demand_guarded
  demand_band := Q.demand_band
  demand_only := Q.demand_only
  demand_loose := Q.demand_loose
  demand_orders := Q.demand_orders
  demand_raiseSideWeight := Q.demand_raiseSideWeight
  demand_transitions := Q.demand_transitions
  demand_growthExtension := Q.demand_growthExtension
  demand_mono := Q.demand_mono
  demand_itemFits := Q.demand_itemFits
  demand_floor := Q.demand_floor
  evaluate := bandRootEvaluation Q hraw
  evaluate_weaken := by
    intro R hR W W' hW hW' h hB T E
    funext sign α
    change bandEvalDomain (i.val + 1) (Q.evaluate R hR W hW (T.weaken h) (E.weaken h)) sign α =
      bandEvalDomain (i.val + 1) (Q.evaluate R hR W' hW' T E) sign α
    by_cases hα : α.1.val ≤ i.val + 1
    · simpa only [bandEvalDomain, if_pos hα] using
        congrFun (congrFun (Q.evaluate_weaken R hR W W' hW hW' h hB T E) sign) α
    · simp only [bandEvalDomain, if_neg hα]
  demand_sameShape := Q.demand_sameShape
  growth_sameShape := Q.growth_sameShape
  growth := Q.growth
  growth_raiseSideWeight := Q.growth_raiseSideWeight
  growthOfBase := Q.growthOfBase
  sideNeed := Q.sideNeed
  sideNeed_raiseSideWeight := Q.sideNeed_raiseSideWeight
  bounds := by
    intro R hR hG W hW ι A E B K hK hside
    obtain ⟨B₀⟩ := Q.bounds R hR hG W hW ι A E B K hK hside
    refine ⟨bandBoundsTransport A E B (fun a => Q.evaluate R hR W hW (A.test a) (E a))
      (i.val + 1) hraw (bandPart_label_le R) (bandPart_use_le R) B₀ ?_⟩
    intro t ht
    have hb := bandPart_transition_band R t ht
    have hlev : t.band.val + 1 ≤ i.val + 1 := by rw [hb]
    exact bandTransitionTransport A E (fun a => Q.evaluate R hR W hW (A.test a) (E a))
      (i.val + 1) hraw (bandPart_label_le R) (bandPart_use_le R)
      t B₀.transitionThreshold B₀.transitionConstant hlev
      (hchildren t.sign t.band t.prefixValues hb) (B₀.transition t ht)

/-- The selected bounds on the graft retain exactly the same sources
on their original owner regions. In particular the comparison factor
chosen before the family is unchanged.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:356–402,407–429. -/
theorem bandRootEstimatesTransport_factor (Q : BandRootEstimates BA₀)
    (hraw : ∀ sign (α : PacketLabel m), α.1.val ≤ i.val + 1 →
      BA₁.atlas.raw sign α = BA₀.atlas.raw sign α)
    (hchildren : ∀ sign (j : Fin m) (α : Space j.val), j = i →
      BA₁.atlas.tree.children sign j α = BA₀.atlas.tree.children sign j α)
    (theta : PacketRequest m n k b → ℝ)
    (source : IndependentDerivatives.BandRootFactorTransport Q theta) :
    IndependentDerivatives.BandRootFactorTransport
      (bandRootEstimatesTransport Q hraw hchildren) theta := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨T, retained⟩ := source R hR hG W hW ι A E B K hK hside
  let L := fun a => Q.evaluate R hR W hW (A.test a) (E a)
  refine ⟨bandBoundsTransport A E B L (i.val + 1) hraw
    (bandPart_label_le R) (bandPart_use_le R) T ?_, ?_⟩
  · intro t ht
    have hb := bandPart_transition_band R t ht
    exact bandTransitionTransport A E L (i.val + 1) hraw
      (bandPart_label_le R) (bandPart_use_le R) t T.transitionThreshold T.transitionConstant
      (by rw [hb]) (hchildren t.sign t.band t.prefixValues hb) (T.transition t ht)
  · exact ⟨retained.factor_nonnegative, retained.common_precision,
      retained.reserve_dominates, retained.sources_retained⟩

end Hilbert16.RetestCompatibility.DerivativePassive
