import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ExplicitRulesVariation
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.Pending.ExplicitGlobalRules
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Seeds
/-! # Free-node provenance on the uncut chart supply paths -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Hilbert16.Blueprint

/- Source: 02-flags.tex:288–336,338–364,389–392; 03-separation.tex:106–112.
seedPaths is the concrete explicitFlagPaths constructor, so obtain its
GlobalRules from explicitFlagPaths_globalRules. Take Sup.variations 0;
each variation has the full seed backstep and copies freeLog, anchor and
uncappedAnchor. Apply globalRules_on_variation before any withStart,
then transport through V.path = Sup.path. No late-member premise is needed. -/
theorem chartVariationSupply_followsFreeRules {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {Tag : Type} {Cr : PacketCore Tag F n b} {W : PacketRequest m n k b}
    (T : PacketTargets Cr W)
    (Sup : ChartVariationSupply E (seedPaths T) (seedOrdinary T)) :
    ∀ q, FollowsFreeRules (Sup.path q) := by
  have hglobal : (seedPaths T).GlobalRules := by
    unfold seedPaths
    exact Hilbert16.FlagPaths.explicitFlagPaths_globalRules
      T.flag T.flag_saturated (Fin.pos T.firstBand) (seedBackstep W)
      (seedBackstep_pos W).le
  obtain ⟨V, _, hpath, _, _⟩ := Sup.variations 0
  intro q
  rw [← hpath]
  exact ExplicitFlagPaths.globalRules_on_variation (seedPaths T) hglobal q (V.path q)
    (V.same_free q) (V.same_anchor q) (V.same_exceptional q) (V.backstep q)

end Hilbert16.OneRateLayers.PathSupply
