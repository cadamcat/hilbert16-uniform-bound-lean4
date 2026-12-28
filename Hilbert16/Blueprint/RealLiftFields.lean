import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftFullData
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.Systems
/-! # Actual real fields with a reselected global lift -/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Preserve the full actual field on its exact chosen product room, changing
only the global real lift along the supplied on-domain equality. Its explicit
path supply is transported separately from the data's own availability.
Source: 04-calculus.tex:95–109,280–313; 05-elimination.tex:319–332,419–450,649–673. -/
def RealPacketField.reselectRealLift (P : RealPacketField Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L P.core.realLift P.core.realDomain) :
    RealPacketField Tag F n b where
  core := P.core.reselectRealLift L hL
  data := P.data.reselectRealLift P.core L hL
  path_supply := PacketPathSupply.reselectRealLift P.core L hL P.data P.path_supply
  value := P.value
  analytic := P.analytic
  actual := P.actual

/-- A supplied old estimate selection transfers to the same actual field and
keeps its chosen response and truncations. Its input remains explicit.
Source: 04-calculus.tex:34–42,101–127,141–158,245–277,1080–1105. -/
def RealPacketField.reselectPlannedEstimates (P : RealPacketField Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L P.core.realLift P.core.realDomain)
    (E : PlannedPacketEstimates P.data) :
    PlannedPacketEstimates (P.reselectRealLift L hL).data :=
  E.reselectRealLift P.core L hL

/-- The output retains the exact original product room; named rooms are only
read through the input's existing domain equalities. All actual functions,
trees, scales and on-room determinations remain the original ones.
Source: 04-calculus.tex:95–109,280–313; 05-elimination.tex:319–332,419–450. -/
def RealPacketField.reselectRestriction (P : RealPacketField Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L P.core.realLift P.core.realDomain)
    {U : Set (Space n)} {V : Set (Space k)}
    (hU : P.core.ordinaryDomain = U) (hV : P.core.freeDomain = V) :
    ProductRestriction P (P.reselectRealLift L hL) U V where
  ordinary_eq := hU
  free_eq := hV
  domain_subset := Set.Subset.rfl
  background_atlas := rfl
  background := rfl
  logarithm := rfl
  lift := fun _ hx => hL hx
  scale := fun _ _ => rfl
  tree := rfl
  value := fun _ _ => rfl

end Hilbert16.Blueprint.Elimination
