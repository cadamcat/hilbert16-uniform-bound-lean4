import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Recursion
import Hilbert16.Blueprint.Elimination.Normalization.TendstoRegimeValue
/-! # The unit test after leading normalization -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A positive result converges at the old selected anchors even when
its own admissible real product has shrunk in the free directions.
Source: `04-calculus.tex:197–205,561–586`, `05-elimination.tex:60–67`. -/
theorem limit_at_anchors {Q : RealPacketField Tag F n b}
    (cut : PacketRestriction P.core Q.core) (L : OrdinaryPacketLimit Q) (sign : Bool) :
    Tendsto (fun a => (Q.value (A.point a) : ℂ)) atTop
      (𝓝 (Germ.value ((Q.core.tree.array sign).coeff 0 : Germ (𝓝 b) ℂ))) := by
  obtain ⟨N, V, point⟩ :=
    packetRestriction_regime_tail_exists cut A (PacketRequest.nonempty m n k b).some
  rw [L.zero_coefficient]
  change Tendsto _ _ (𝓝 (L.value b : ℂ))
  apply (tendsto_add_atTop_iff_nat N).mp
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (L.tendsto_regime_value V)).congr ?_
  intro a
  change (Q.value (V.point a) : ℂ) = _
  rw [point]

namespace Endpoint

variable (X : Endpoint source) (i : Fin (X.d + 1))

end Endpoint
end Hilbert16.CleanRoom
