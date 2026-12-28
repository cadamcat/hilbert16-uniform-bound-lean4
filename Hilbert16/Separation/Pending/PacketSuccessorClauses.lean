import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.Separation.SuccessorFamilies
/-!
# The packet clauses consumed by the first-leaf families

All three are fields of the uniform forward anchor production of the packet data
(`UniformForwardAnchorProduction.forward_families`): controlled successor families, exponential
ordinary probes inside every compact neighborhood of the germ point, and aimed slow families
through the targets of planned requests.
Source: 03-separation.tex:91–105,1148–1166,1211–1287,1336–1354,1380–1392; 04-calculus.tex:704–790.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Controlled successor families exist for the actual packet data.
Source: 03-separation.tex:91–105,1211–1287,1336–1354,1380–1392. -/
theorem packet_successor_families (D : PacketData C) : PacketSuccessorFamilies D :=
  D.uniform_forward_anchors.forward_families.successors.toCertifiedSuccessorFamilyClause

/-- Exponential ordinary probes exist inside every compact neighborhood of the germ point (the
production's probes at one prescribed request without retained joins).
Source: 03-separation.tex:1148–1166,1288–1299,1335–1374. -/
theorem packet_exponential_probes (D : PacketData C) (K : Set (ComplexSpace n))
    (hK : IsCompact K) (hb : K ∈ 𝓝 (fun j => (b j : ℂ))) : PacketExponentialProbes D K :=
  (D.uniform_forward_anchors.forward_families.probes K hK hb).toCertifiedProbeClause
    { Classical.choice (Hilbert16.ExactZeroCharts.packet_request_nonempty m n k b) with
      retainedJoins := ∅ } rfl

/-- Through every target sequence of a planned request runs, along a subsequence, an aimed
controlled history family whose ordinary tests are slow on a common strip.
Source: 04-calculus.tex:704–790; 03-separation.tex:1148–1166,1288–1299. -/
theorem packet_slow_target_families (D : PacketData C) : PacketSlowTargetFamilies D :=
  D.uniform_forward_anchors.forward_families.aimed.toCertifiedAimedFamilyClause

end Hilbert16.Separation
