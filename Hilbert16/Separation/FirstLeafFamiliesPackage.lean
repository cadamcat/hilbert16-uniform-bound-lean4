import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.Pending.FirstLeafProbeSupplyExists
import Hilbert16.Separation.Pending.FirstLeafTargetPlanExists
import Hilbert16.Separation.Pending.PacketSuccessorClauses
/-!
The first-leaf probe and target families from the common uniform first-leaf core, with the
packet clauses `packet_successor_families` (controlled successor families),
`packet_exponential_probes` (exponential ordinary probes) and `packet_slow_target_families` (slow
history families through targets) as the named cross-region inputs.
Source: 03-separation.tex:91–105,1128–1166,1198–1209,1288–1299,1335–1427; 04-calculus.tex:704–790.
-/

open Hilbert16.Separation

namespace Hilbert16.Blueprint.Packages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The probe supply from the core, the successor clause and the exponential probes.
Source: 03-separation.tex:1128–1166,1198–1209,1288–1299,1335–1427. -/
theorem separation_first_leaf_probe_families_proof (C : PacketCore Tag F n b)
    (D : PacketData C) (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (construct : FirstLeafIsolationConstruction C D ν) :
    ∃ V : PacketPathSupply C D, Nonempty (FirstLeafProbeSupply V ν) :=
  firstLeafProbeSupply_of_clauses D ν first (packet_successor_families D)
    (fun K hK hb => packet_exponential_probes D K hK hb)

/-- The target plan from the core, the successor clause and slow target families.
Source: 03-separation.tex:228–235,1128–1147,1288–1299,1335–1427; 04-calculus.tex:704–790. -/
theorem separation_first_leaf_target_families_proof (C : PacketCore Tag F n b)
    (D : PacketData C) (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (construct : FirstLeafIsolationConstruction C D ν)
    (germs : (C.tree.array true).coeff ν = (C.tree.array false).coeff ν) :
    Nonempty (FirstLeafTargetPlan C D ν) :=
  firstLeafTargetPlan_of_clauses D ν first germs (packet_successor_families D)
    (packet_slow_target_families D)

end Hilbert16.Blueprint.Packages
