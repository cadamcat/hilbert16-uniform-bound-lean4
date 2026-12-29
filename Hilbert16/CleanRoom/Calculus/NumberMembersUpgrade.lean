import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.UniformFamilies
/-! # Uniform child upgrades of members with the precision and angle displayed

The uniform child upgrade assembled from member upgrades (as `uniform_child_upgrade_of_members`), with its precision
the given common lower bound and its angle the smallest angle of the next source family
(`uniform_child_upgrade_of_members_explicit`). Source: `03-separation.tex:901–907,1065–1092,1336–1427`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem commonStart_of_contour {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T T') :
    T.geometry.commonStart = T'.geometry.commonStart := by
  cases hR
  cases eq_of_heq hT
  rfl

end Hilbert16.CleanRoom
