import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionSensitivityAssembly
/-! # The chain relative to the already active flag

An earlier completed block may already have introduced records and
scale levels. The new chain is selected relative to that active flag.
Its converted nodes are therefore also fresh with respect to the
original smaller retained flag. The derivative test itself is the
same test on the enlarged physical chart.
Source: `05-elimination.tex:138–175,636–673,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I U : Endpoint source} {p : Promotion l I.m I.k}
  {old : Retention X I} {active : Retention Y I} {w : StageWidth U}
  {ξ : Fin (U.n+U.k)} {insertion : Prop}

/-- Read the same selected residual chain relative to the original
retained positions. All logarithmic and derivative data remain on
the actual enlarged chart. -/
theorem ResidualChain.weaken_retention (chain : ResidualChain p active U w ξ insertion)
    (nodes : range old.node ⊆ range active.node) (free : range old.free ⊆ range active.free) :
    ResidualChain p old U w ξ insertion := by
  obtain ⟨same,length,node,sole,fresh,first,adj,direct,terminal,size,ratio⟩ := chain
  refine ⟨same,length,node,sole,fun i => ⟨fun h => (fresh i).1 (nodes h),(fresh i).2⟩,
    first,adj,direct,?_,size,ratio⟩
  intro j hj
  exact ⟨fun h => (terminal j hj).1 (free h),(terminal j hj).2⟩

#print axioms ResidualChain.weaken_retention

end Hilbert16.CleanRoom
