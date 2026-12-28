import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-!
# Retesting a field on saturated extensions of its anchor flag

A packet library retestable for elimination satisfies the chart calculus on each saturated
extension used by the elimination, in addition to the germ invariance recorded by
`RetestableField` (`05-elimination.tex:1038–1051`). The extension a coordinate promotion uses is
the saturated extension of the anchor flag by the logarithm chain of the vanishing quantity
(`02-flags.tex:94–188`; `05-elimination.tex:100–150`). The old primitives are retested on the
extended flag before the new ordinary substitution (`04-calculus.tex:1107–1144`). The result is a
retest input of the field on the extended flag that keeps every ordinary input and every old free
input of the field: the new bounded residuals and the new free nodes are new inputs, passive in
the map (they do not enter the old field). Its anchors carry the extension's flag data, and its
backgrounds have bounded jets on boxes about the anchors. The chart calculus preserves this
property and cannot create it (`04-calculus.tex:1139–1144`), so it is a property of the library,
produced with the primitive data. The promotion itself is then a regular implicit substitution on
the raised field (`05-elimination.tex:130–135,166–172`).
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}

/-- A retest of the field onto a saturated extension `S` of the flag of the regime `A`. The
context lives on the extended flag (its nodes, free nodes, dependent coefficients and old nodes are
those of `S`, through the order isomorphism `node`); its ordinary inputs are those of `S`, among
them the field's ordinary inputs (`S.retainedOrdinary`), and its free inputs are those of `S`,
among them the old free inputs. The map keeps the field's ordinary and free inputs, so the new
inputs are passive. Along a subsequence `along` of the extension's index the context anchors carry
the extension's scales and ordinary values and hit the field's anchors exactly. The backgrounds of
the context have bounded jets on boxes about its anchors: one room in every direction other than
the old free ones (so including a new free node), an anchor-dependent room in the old free
directions, inside the context's room, the rooms chosen per jet order.
Source: `05-elimination.tex:100–150,118–131,254–258,1038–1051`; `02-flags.tex:94–188,563–568`;
`04-calculus.tex:154–158,227–231,663–681,1107–1144`. -/
structure FlagRaise {b : Space n} (P : RealPacketField Tag F n b)
    (A : PacketRegimeWitness P.core)
    (S : FlagSaturation (EliminationCharts.packetOrdinaryFlag P.core A)) where
  input : FieldRetestInput P A
  node : Fin input.scaleCount ≃o Fin S.scaleCount
  free : Fin input.freeCount ≃ Fin S.freeCount
  ordinary : Fin input.ordinaryCount ≃ Fin S.ordinaryCount
  free_nodes : ∀ j, node (input.signature.freeNode j) = S.signature.freeNode (free j)
  coefficients : ∀ i j,
    S.signature.coefficient (node i) (node j) = input.signature.coefficient i j
  old_nodes : ∀ i, node (input.oldNode i) = S.oldNode i
  /-- The field's ordinary inputs, among the context's: those retained by `S`. -/
  lower : Fin n ↪ Fin input.ordinaryCount
  lower_retained : ∀ i, ordinary (lower i) = S.retainedOrdinary i
  lower_map : ∀ x ∈ input.context.core.realDomain, ∀ i,
    input.map x (Fin.castAdd k i) = input.context.ordinaryInput x (lower i)
  /-- Before any new ordinary substitution on the extended flag, the limiting ordinary map of the
  retest is the coordinate projection onto the retained ordinary inputs
  (`04-calculus.tex:1121–1124`; `05-elimination.tex:1038–1046`). -/
  lower_ordinary : ∀ t i, input.ordinary t i = t (lower i)
  /-- Before any new ordinary substitution on the extended flag, the coordinate-increment packets
  relative to the retained ordinary projection have identically zero formal arrays
  (`04-calculus.tex:1121–1124,1133–1135`; `05-elimination.tex:1045–1046`). -/
  increment_zero : ∀ i, (input.increment i).core.tree.array.IsZero
  along : ℕ → ℕ
  along_strictMono : StrictMono along
  hit : ∀ q, input.map (input.anchors.point q) = A.point (S.subsequence (along q))
  anchor_scale : ∀ q i, input.anchors.flag.scale q i = S.flag.sequence.scale (along q) (node i)
  anchor_ordinary : ∀ q j,
    input.context.ordinaryInput (input.anchors.point q) j = S.flag.ordinary (along q) (ordinary j)
  /-- Bounded background jets of the context on boxes about its anchors, one jet order at a
  time: for each order, a room in every direction other than the old free ones (so including a
  new free node) and an anchor-dependent room in the old free directions, inside the context's
  room. The rooms may depend on the order: the source's assertions are uniform for every fixed
  finite request, on working domains that the request may narrow. The new free directions have a
  fixed room: at the raise the new nodes are unused and the new inputs passive (the refinement
  lemma retests with identity transitions at unused new nodes, and later pullback introduces their
  dependence, `04-calculus.tex:1112–1113,1122–1123,1131–1135`), so the context's backgrounds do not
  read them; the elimination holds only the original free inputs fixed and counts the new free
  coordinates among the inverse coordinates, with absolute increments (`05-elimination.tex:96–98`),
  which is where the chart's fixed room in a new free direction is read (the conditioning and the
  current scale chart, whose anchor-dependent rooms are in the original free inputs only). The
  anchor-dependent room of `02-flags.tex:563–568` concerns perturbations of the free inputs of the
  regime, the old ones here. The bound is a constant: the
  packet calculus supplies bounded background jets (`05-elimination.tex:125–129`, "using the
  bounded background jets supplied by the packet calculus"), common bounds for the finitely many
  real jets of one finite request on a fixed compact ordinary box (`04-calculus.tex:46–57`,
  `154`); the polylogarithmic form of `UniformBackgroundJets` is the weaker hypothesis read at a
  promotion scale.
  Source: `05-elimination.tex:96–98,118–131`; `02-flags.tex:563–568`;
  `04-calculus.tex:46–57,154–158,227–231,663–681,1107–1135`. -/
  jets : ∀ order : ℕ, ∃ (room K : ℝ) (freeRoom : ℕ → ℝ), 0 < room ∧ 0 < K ∧
    (∀ q, 0 < freeRoom q) ∧ ∀ᶠ q in atTop, ∀ x, dist x (input.anchors.point q) < room →
      (∀ l : Fin k, dist (x (Fin.natAdd input.ordinaryCount (input.oldFree l)))
        (input.anchors.point q (Fin.natAdd input.ordinaryCount (input.oldFree l))) <
          freeRoom q) →
      x ∈ input.context.core.realDomain ∧ ∀ i : Fin input.scaleCount,
        i ∉ Set.range input.signature.freeNode →
        ‖iteratedFDeriv ℝ order (fun y => input.context.core.realBackgroundFunction y i) x‖ ≤ K

  added_affine_background :
    ∀ (i : Fin input.scaleCount),
      i ∉ Set.range input.oldNode → i ∉ Set.range input.signature.freeNode →
      ∀ (ℓ : Space S.ordinaryCount →L[ℝ] ℝ) (c : ℝ),
        (∀ y ∈ S.flag.chart,
          S.flag.backgroundValue (node i) y =
            ℓ (fun j => y (Fin.castAdd S.scaleCount j)) + c) →
        ∀ x ∈ input.context.core.realDomain,
          input.context.core.realBackgroundFunction x i =
            ℓ (fun j => input.context.ordinaryInput x (ordinary.symm j)) + c

/-- The passive refinement input carried by a flag raise (`04-calculus.tex:1121–1135`;
`05-elimination.tex:1038–1046`). -/
def FlagRaise.passiveInput {b : Space n} {P : RealPacketField Tag F n b}
    {A : PacketRegimeWitness P.core}
    {S : FlagSaturation (EliminationCharts.packetOrdinaryFlag P.core A)}
    (K : FlagRaise P A S) : PassiveFieldRetestInput P A where
  toFieldRetestInput := K.input
  lower := K.lower
  lower_map := K.lower_map
  lower_ordinary := K.lower_ordinary
  increment_zero := K.increment_zero

/-- Every free-preserving saturated extension admits a field raise, including extensions
whose new dependent backgrounds may depend on scale variables. -/
def UnrestrictedPromotionRefinable {b : Space n} (P : RealPacketField Tag F n b) : Prop :=
  ∀ (A : PacketRegimeWitness P.core)
    (S : FlagSaturation (EliminationCharts.packetOrdinaryFlag P.core A)),
    (∀ j, S.oldNode (F.freeNode j) ∈ Set.range S.signature.freeNode) →
    Nonempty (FlagRaise P A S)


/-- The field admits a raise on each free-preserving saturated extension whose new
 dependent backgrounds are analytic in the ordinary coordinates. The ordinary neighborhood
 is chosen for each individual extension of each regime.
 Source: 02-flags.tex:25–49,115–130,180–182; 04-calculus.tex:1107–1144;
 05-elimination.tex:100–150,254–258,1038–1051. -/
def PromotionRefinable {b : Space n} (P : RealPacketField Tag F n b) : Prop :=
  ∀ (A : PacketRegimeWitness P.core)
    (S : FlagSaturation (EliminationCharts.packetOrdinaryFlag P.core A)),
    (∀ j, S.oldNode (F.freeNode j) ∈ Set.range S.signature.freeNode) →
    S.OrdinaryAddedBackgrounds →
    Nonempty (FlagRaise P A S)

end Hilbert16.Blueprint.Elimination
