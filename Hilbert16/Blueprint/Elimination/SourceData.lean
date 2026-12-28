import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.Elimination.FlagRefinement
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe
/-!
# Source data of the packet library used by elimination

Elimination retains the original finite packet construction together with
retestability on refined flags and bounded jets of current backgrounds near
the anchors. The construction comes from the original compiler and follows
its selected packet operations; it is not inferred from either certificate.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Background jets along a point sequence, measured in a scale tending to
zero, one jet order at a time: for each order, on a room about the points (an
ordinary radius and a room in the original free inputs that may depend on the
point) the field is defined and the backgrounds of its dependent nodes have
their jets of that order bounded by a power of `1 + |log scale|`. The rooms may
depend on the order, as for every finite request of the packet calculus; a
reader of finitely many orders takes the smallest of their rooms. The scale
enters only the jet bound; a uniform bound is the case `L = 0`.
Source: `05-elimination.tex:118–131`; `04-calculus.tex:110–125,154–158,227–229`;
`02-flags.tex:25–31,563–568`. -/
def UniformBackgroundJets {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b)
    (pt : ℕ → Space (n + k)) (scale : ℕ → ℝ) : Prop :=
  Tendsto scale atTop (𝓝 0) ∧ (∀ᶠ q in atTop, 0 < scale q) ∧
  ∀ order : ℕ, ∃ (room : ℝ) (freeRoom : ℕ → ℝ), 0 < room ∧
    (∀ q, 0 < freeRoom q) ∧
    (∀ᶠ q in atTop, ∀ x,
      dist x (pt q) < room →
      dist (P.freeInput x) (P.freeInput (pt q)) < freeRoom q →
      x ∈ P.core.realDomain) ∧
    ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ᶠ q in atTop, ∀ x,
      dist x (pt q) < room →
      dist (P.freeInput x) (P.freeInput (pt q)) < freeRoom q →
      ∀ i : Fin m, i ∉ Set.range F.freeNode →
        ‖iteratedFDeriv ℝ order
          (fun y => P.core.realBackgroundFunction y i) x‖ ≤
          K * (1 + |Real.log (scale q)|) ^ L

/-- Background jets along the anchors of a regime, read at every vanishing
scale: the bounded background jets supplied by the packet calculus, one jet
order at a time, on an ordinary room about the anchors and a room in the
original free inputs that may depend on the anchor. For each chosen scale `σ`
and each jet order the witness (the ordinary room, the free rooms and the
constants) is fixed across the anchor index; one room shared by all choices of
`σ`, or by all orders, is not asserted. Bounded jets on the rooms
of each order give the witness at every scale, and a promotion reads them at its own
scale with no comparison between scales. Normalization, the regular derivative coordinate, its
center and its center coefficients keep them: these steps compose no
power-conditioned map, whose power loss no power of `1 + |log scale|` bounds.
Source: `05-elimination.tex:118–131,223–230,687–749`; `04-calculus.tex:110–125,154–158`;
`02-flags.tex:25–31,563–568`. -/
def ScaledBackgroundJets {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) : Prop :=
  ∀ σ : ℕ → ℝ, Tendsto σ atTop (𝓝 0) → (∀ᶠ q in atTop, 0 < σ q) →
    UniformBackgroundJets P A.point σ

/-- A field of the retestable packet library: it is retestable along every one
of its regimes. Retestability is a property of the library built from the
primitive data, not of a selected regime.
Source: `05-elimination.tex:1038–1051,1064–1066`; `11-counting.tex:881–923`. -/
def RetestableField {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) : Prop :=
  ∀ A : PacketRegimeWitness P.core, FieldRetestable P A

/-- The source data of the packet library at a field and a regime, including
the finite construction of that same field: the field belongs to the retestable library (Definition 5.15), its backgrounds have
bounded jets near the anchors, read at every vanishing scale, and it is
retestable on the flag refinement of every coordinate promotion (the first half
of Definition 5.15, the hypothesis of the refinement lemma on the flags the
promotions use).
Source: `05-elimination.tex:100–150,118–131,1038–1051,1064–1066`;
`04-calculus.tex:1107–1118,1139–1149`. -/
structure EliminationSource {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) : Prop where
  retestable : RetestableField P
  jets : ScaledBackgroundJets P A
  /-- Source: `05-elimination.tex:100–150,1038–1051`; `04-calculus.tex:1107–1149`. -/
  refinable : PromotionRefinable P
  /-- The original finite construction of this same field precedes later
  derivative and accuracy requests. Source: `05-elimination.tex:236–239,264–268,310–314`;
  `11-counting.tex:838–854,872–894`. -/
  recipe : Nonempty (Hilbert16.RetestCompatibility.SourceFieldRecipe P)

end Hilbert16.Blueprint.Elimination
