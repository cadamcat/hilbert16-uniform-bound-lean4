import Hilbert16.Blueprint.Elimination.DerivativeCenter.DerivativeCoordinate
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.RecordCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe
/-!
# Revalidation of retestable fields on a chart that refines the flag

A chart whose recipe enlarges the saturated flag revalidates a field only when
the field's primitive data can be retested on the enlarged flag; chart calculus
keeps this property but cannot manufacture it. The relative revalidation
capability therefore takes a field of the retestable library and returns a
field of the library, so that successive revalidations compose.

Retestability of a derived field is a property of the recipe that produced
it, not a consequence of positivity, flag, room, actual values or an ordinary
limit. It is carried as sidecar evidence next to the records that produce the
derived fields, only where those fields are revalidated: the physical
coordinates of a chart that are pulled back again, and the pullbacks of the
primitive ordinary coordinates through a derivative coordinate.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- The relative revalidation capability of a completed chart with its
physical coordinates: every positive field of the retestable library on the
flag and whole room of the original field pulls back along the actual chart
map to a positive field of the library on the flag and whole room of the
chart field, with the composed ordinary limiting germ.
Source: `04-calculus.tex:1089–1118,1139–1144`;
`05-elimination.tex:255–260,319–332,475–493,1038–1051`. -/
def FullPacketChart.RetestablePullback {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    (C : FullPacketChart P A) (physical : OrdinaryChartCoordinates C) : Prop :=
  ∀ Y : RealPacketField Tag F n b, Y.Positive → SamePacketFlag P Y →
    P.core.realDomain ⊆ Y.core.realDomain → RetestableField Y →
    ∀ hlimit : OrdinaryPacketLimit Y,
      ∃ y : RealPacketField C.Tag C.signature
          (C.activeOrdinary + C.exogenousOrdinary) C.ordinaryPoint,
        y.Positive ∧ SamePacketFlag C.field y ∧
        C.field.core.realDomain ⊆ y.core.realDomain ∧
        (∀ x ∈ C.field.core.realDomain, y.value x = Y.value (C.chart.map x)) ∧
        RetestableField y ∧
        ∃ L : OrdinaryPacketLimit y,
          L.value =ᶠ[𝓝 C.ordinaryPoint]
            fun t => hlimit.value (fun i => (physical.limiting i).value t)

/-- The physical coordinates of a chart belong to the retestable library.
Sidecar evidence, required only where these coordinates are revalidated on a
further chart and returned for the output coordinates there; it is not a
clause of every chart's coordinates.
Source: `04-calculus.tex:1107–1118,1139–1144`; `05-elimination.tex:1038–1051`;
`11-counting.tex:881–923`. -/
def RetestablePhysicalCoordinates {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    {C : FullPacketChart P A} (X : OrdinaryChartCoordinates C) : Prop :=
  ∀ i, RetestableField (X.coordinate i)

/-- Producer-side retestability evidence of a derivative coordinate: each
original ordinary coordinate, a primitive packet of the retestable library on
the flag of the field, pulled back by the rotation and the inverse of the
derivative coordinate, is a positive field of the library on the flag and
whole room of the coordinate field, with limiting value the original
coordinate of the limiting point. Produced together with the derivative
coordinate by its recipe; not a clause of the record.
Source: `04-calculus.tex:95–109,1107–1118,1139–1144`;
`05-elimination.tex:255–260,710–724,1038–1051`. -/
def DerivativeCoordinate.RetestablePrimitiveCoordinates {Tag : Type} {m k n : ℕ}
    {F : FlagSignature m k} {b : Space (n + 1)} {P : RealPacketField Tag F (n + 1) b}
    {limit : OrdinaryPacketLimit P} {A : PacketRegimeWitness P.core}
    (C : DerivativeCoordinate P limit A) : Prop :=
  ∀ i : Fin (n + 1), ∃ c : RealPacketField C.CoordinateTag F (n + 1) 0,
    c.Positive ∧ SamePacketFlag C.coordinate c ∧
    C.coordinate.core.realDomain ⊆ c.core.realDomain ∧
    (∀ x ∈ C.coordinate.core.realDomain,
      c.value x = P.ordinaryInput (C.rotation.map (C.inverse.map x)) i) ∧
    RetestableField c ∧ ∃ L : OrdinaryPacketLimit c, L.value 0 = b i

end Hilbert16.Blueprint.Elimination
