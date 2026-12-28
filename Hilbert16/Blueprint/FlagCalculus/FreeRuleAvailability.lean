import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.Systems
/-!
# Free continuation rules of the selected paths

The explicit free continuation rules of a path restrict to its domain, node
by node, and they are kept by every continuation on the same path.
Source: 02-flags.tex:288–336,389–392; 03-separation.tex:106–112,959–977.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- The free continuation rules of one coherent witness restrict, node by node,
to the domain of the path. -/
theorem FollowsFreeRules.exists_freeNodeRule {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (h : FollowsFreeRules P) (t : Fin k) :
    ∃ (seq : FlagSequence F) (q : ℕ) (backstep : ℝ) (tuning : Fin k → ℝ),
      FreeNodeRule seq q P backstep tuning t :=
  let ⟨seq, q, backstep, tuning, hrule⟩ := h
  ⟨seq, q, backstep, tuning, GlobalFreeNodeRule.on_domain seq q P backstep tuning t (hrule t)⟩

/-- A continuation on the same path keeps the free continuation rules. -/
theorem SamePacketPath.followsFreeRules {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) (hT : FollowsFreeRules T.path) : FollowsFreeRules U.path :=
  followsFreeRules_of_same_functions T.path U.path h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1 hT

end Hilbert16.Blueprint
