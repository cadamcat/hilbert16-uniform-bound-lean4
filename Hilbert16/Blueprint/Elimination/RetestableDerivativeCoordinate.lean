import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.CenterCoefficients.CenterCoefficientData
import Hilbert16.Blueprint.Elimination.CommonFlags
import Hilbert16.Blueprint.Elimination.DerivativeCenter.DerivativeCoordinate
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinaryJet
import Hilbert16.Blueprint.Elimination.DerivativeCenter.RemoveWidth
import Hilbert16.Blueprint.Elimination.FlagRefinement
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.RetestablePullback
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe
/-!
# Retestability evidence produced with a derivative coordinate

The fields that the elimination reads off a derivative coordinate and
revalidates on later charts are the pullbacks of the original ordinary
coordinates and the lower ambient-derivative center coefficients. They belong
to the retestable library because they are built by the derivative recipe
from a field of the library; this is evidence produced with the derivative
coordinate, not a clause of its record. The evidence also keeps a closed
receipt of the same selected input root, so its construction survives rebase.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Filter
open scoped Topology

/-- Background jets of the center field of a derivative coordinate near the
projections of its anchors, read at every vanishing scale, one jet order at a
time. The center chart is reached from the field by the affine rotation, the
regular inverse of the derivative coordinate and the zero-width section, whose
bounds on rooms fixed with each order (`05-elimination.tex:184–210` with all
powers zero) are fixed with the recipe; the record of the
derivative coordinate keeps the value pullbacks, not these bounds, so the jets
are produced with the derivative coordinate.
Source: `05-elimination.tex:118–131,184–230,710–749`; `04-calculus.tex:110–125,154–158`. -/
def DerivativeCoordinate.CenterJets {Tag : Type} {m k n : ℕ}
    {F : FlagSignature m k} {b : Space (n + 1)} {P : RealPacketField Tag F (n + 1) b}
    {limit : OrdinaryPacketLimit P} {A : PacketRegimeWitness P.core}
    (C : DerivativeCoordinate P limit A) : Prop :=
  ∀ σ : ℕ → ℝ, Tendsto σ atTop (𝓝 0) → (∀ᶠ q in atTop, 0 < σ q) →
    UniformBackgroundJets C.center (fun q => removeWidth (C.anchors.point q)) σ

/-- Background jets of the center-coefficient field near the projections of
the derivative anchors, read at every vanishing scale. The field shares the
flag of the center (`CenterCoefficientData.flag`), so its backgrounds are those
of the center on its own room; the rooms about the projected anchors, one for
each jet order, are fixed when the coefficients are restricted to a common
room, so the jets are produced with the coefficients.
Source: `05-elimination.tex:118–131,731–760`; `04-calculus.tex:110–125,154–158`. -/
def CenterCoefficientData.FieldJets {Tag : Type} {m k n : ℕ}
    {F : FlagSignature m k} {b : Space (n + 1)} {P : RealPacketField Tag F (n + 1) b}
    {limit : OrdinaryPacketLimit P} {A : PacketRegimeWitness P.core}
    {C : DerivativeCoordinate P limit A} (D : CenterCoefficientData C) : Prop :=
  ∀ σ : ℕ → ℝ, Tendsto σ atTop (𝓝 0) → (∀ᶠ q in atTop, 0 < σ q) →
    UniformBackgroundJets D.field (fun q => removeWidth (C.anchors.point q)) σ

/-- Retestability evidence of a derivative coordinate, produced by its recipe:
its coordinate and center pullbacks keep the retestable library (the relative
forms of `coordinate_pullback` and `center_pullback`: the inverse, rotation
and zero-width section are charts of the recipe, `04-calculus.tex:1107–1118`),
the coordinate pullback keeps a leading coefficient one at the first exponent
of nonzero coefficient (`04-calculus.tex:336–346,1101–1104`), the pullbacks of the original
ordinary coordinates are fields of the retestable library, and every ambient jet of the prepared field in the solved
direction, restricted to the center, is a positive field of the library on the
flag and whole room of the center field, with the corresponding limiting germ
at the limiting center root (finite derivatives and the center restriction of
a field of the library stay in the library). The coordinate field and the
center field themselves are fields of the library, and their background jets
near the anchors, one jet order at a time (bounded near `C.anchors`, and read
at every vanishing scale along the projected anchors,
`DerivativeCoordinate.CenterJets`), are produced with them: the record keeps
their values, flags, rooms and limits, not their formal trees nor the
fixed-room bounds of the regular inverse, so the source-data transfers to the
coordinate and to the center read these certificates. The closed receipt of
the original selected input is retained with the evidence; the current rebased
field is not substituted for that root.
Source: `04-calculus.tex:95–109,663–694,1107–1118,1139–1144`;
`05-elimination.tex:118–131,184–230,255–260,710–759,1038–1051`; `11-counting.tex:881–923`. -/
structure DerivativeCoordinate.RetestableRecipe {Tag : Type} {m k n : ℕ}
    {F : FlagSignature m k} {b : Space (n + 1)} {P : RealPacketField Tag F (n + 1) b}
    {limit : OrdinaryPacketLimit P} {A : PacketRegimeWitness P.core}
    (C : DerivativeCoordinate P limit A) : Prop where
  coordinate : ∀ X : RealPacketField Tag F (n + 1) b, X.Positive →
    SamePacketFlag P X → P.core.realDomain ⊆ X.core.realDomain → RetestableField X →
    ∀ hlimit : OrdinaryPacketLimit X,
      ∃ c : RealPacketField C.CoordinateTag F (n + 1) 0,
        c.Positive ∧ SamePacketFlag C.coordinate c ∧
          C.coordinate.core.realDomain ⊆ c.core.realDomain ∧
          (∀ x ∈ C.coordinate.core.realDomain,
            c.value x = X.value (C.rotation.map (C.inverse.map x))) ∧
          (∀ sign (ν : Retest.FlagExponent m),
            (∀ μ, μ < ν → (X.core.tree.array sign).coeff μ = 0) →
              ∀ μ, μ < ν → (c.core.tree.array sign).coeff μ = 0) ∧
          (∀ sign (ν : Retest.FlagExponent m),
            (∀ μ, μ < ν → (X.core.tree.array sign).coeff μ = 0) →
              (X.core.tree.array sign).coeff ν = 1 → (c.core.tree.array sign).coeff ν = 1) ∧
          RetestableField c ∧
          ∃ L : OrdinaryPacketLimit c, L.value =ᶠ[𝓝 0] fun t =>
            hlimit.value (b + C.linear (Function.update t (Fin.last n) (C.solvedLimit.value t)))
  center : ∀ X : RealPacketField Tag F (n + 1) 0, X.Positive →
    SamePacketFlag C.prepared X → C.prepared.core.realDomain ⊆ X.core.realDomain →
    RetestableField X → ∀ hlimit : OrdinaryPacketLimit X,
      ∃ c : RealPacketField C.CoordinateTag F n 0,
        c.Positive ∧ SamePacketFlag C.center c ∧ C.center.core.realDomain ⊆ c.core.realDomain ∧
          (∀ x ∈ C.center.core.realDomain,
            c.value x = X.value (C.inverse.map (C.center_map.map x))) ∧
          RetestableField c ∧
          ∃ L : OrdinaryPacketLimit c, L.value =ᶠ[𝓝 0] fun y =>
            hlimit.value (Function.update (Fin.snoc y 0) (Fin.last n)
              (C.solvedLimit.value (Fin.snoc y 0)))
  primitive : C.RetestablePrimitiveCoordinates
  jets : ∀ order : ℕ, ∃ c : RealPacketField C.CoordinateTag F n 0,
    c.Positive ∧ SamePacketFlag C.center c ∧ C.center.core.realDomain ⊆ c.core.realDomain ∧
    (∀ x ∈ C.center.core.realDomain,
      c.value x = lastOrdinaryJet order C.prepared.value (C.inverse.map (C.center_map.map x))) ∧
    RetestableField c ∧ ∃ L : OrdinaryPacketLimit c, L.value =ᶠ[𝓝 0] fun y =>
      ambientJet (List.replicate order (Fin.last n)) C.preparedLimit.value
        (Function.update (Fin.snoc y 0) (Fin.last n) (C.solvedLimit.value (Fin.snoc y 0)))
  coordinateField : RetestableField C.coordinate
  /-- Bounded background jets of the coordinate field near its anchors, one order
  at a time: the background jets of the field, bounded near its anchors, composed
  with the jets of the chart `rotation ∘ inverse` on the rooms of each order.
  Source: `05-elimination.tex:118–131,184–230,710–735`; `04-calculus.tex:227–229`. -/
  coordinateJets : NearBackgroundJets C.coordinate C.anchors.point
  centerField : RetestableField C.center
  centerJets : C.CenterJets
  /-- The coordinate field is retestable on the flag refinements of its promotions,
  produced with the recipe from those of the field (the refinement lemma carries the
  primitive data through the recipe). Source: `04-calculus.tex:1107–1149`;
  `05-elimination.tex:100–150,710–730,1038–1051`. -/
  coordinateRefinable : PromotionRefinable C.coordinate
  /-- The center field is retestable on the flag refinements of its promotions.
  Source: `04-calculus.tex:1107–1149`; `05-elimination.tex:100–150,731–748,1038–1051`. -/
  centerRefinable : PromotionRefinable C.center
  /-- The prepared field (the retained base of the jet packet of the affine rotation of the
  field) belongs to the retestable library (the rotation and the ambient jet are charts of the
  recipe, `04-calculus.tex:95–109,1107–1118`). The
  center sums of its ordinary jets are formed on it before they are centered
  (`05-elimination.tex:735–748`). Source: `04-calculus.tex:95–109,1107–1118`;
  `05-elimination.tex:710–748,1038–1051`. -/
  preparedField : RetestableField C.prepared
  /-- The receipt concerns the original selected root, even after the current
  source is rebased. Source: `05-elimination.tex:264–268,310–314,710–724`;
  `04-calculus.tex:1107–1118`. -/
  source : Nonempty (Hilbert16.RetestCompatibility.SourceFieldRecipe C.sourceInput)

end Hilbert16.Blueprint.Elimination
