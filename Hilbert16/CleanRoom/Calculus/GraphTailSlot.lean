import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphAssembly
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Old scalars represented by a tail library over the context

When the old raws have later tail data over the context of a regular square, one library of
coefficient tails represents them on the solved graph. Such a slot is a pulled back slot.
Source: `04-calculus.tex:905–953,1012–1048,1068–1105`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {G : LiftedImplicitGraph S R B}

/-- One basis entry represents exactly the old scalar's tree and
determinations. Pull back this entry on the same solved graph as the
backgrounds and retain its leading germ on the ordinary branch. The central
germ is read with the erased determination itself: the central graph is the
holomorphic first-band root, and the first band keeps the erased tag.
Source: `04-calculus.tex:905–922,1068–1105`. -/
def graphSlot {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    {L : OldImplicitTailLibrary S tails basis} {T : ImplicitTailAtlases L G}
    (K : ImplicitGraphPacketAtlases T)
    (Q : RealPacketField Tag F (n + q) (Fin.append b u)) (Z : PacketCore G.Lift F n b) : Prop :=
  (∃ i : basis.Index, basis.start i = 0 ∧
    (basis.atlas i).tree = Q.core.tree ∧ (basis.atlas i).raw = Q.core.raw ∧
    Z.tree = (T.atlas (L.basisIndex i)).tree ∧
    ∀ sign α, LocalLiftedInclusion (Z.raw sign α) ((T.atlas (L.basisIndex i)).raw sign α)) ∧
  LocalLiftedInclusion Z.central (G.central.pullback G.erase Q.core.central) ∧
  Z.backgroundAtlas = K.context.backgroundAtlas ∧ Z.logarithm = K.context.logarithm ∧
  Z.realLift = K.context.realLift ∧ Z.realDomain = K.context.realDomain ∧
  (∃ forget : Z.PrimitiveLift → Q.core.PrimitiveLift,
    ∀ t, forget (Z.primitiveLift t) = Q.core.primitiveLift (G.erase t)) ∧
  (∀ y ∈ Z.realDomain, let x := realOrdinaryGraphInput y (B.value y)
    x ∈ Q.core.realDomain ∧ Z.realFunction y = (Q.value x : ℂ) ∧
    Z.realScaleFunction y = Q.scale x) ∧
  (Q.core.tree.array.IsZero → Z.tree.array.IsZero) ∧
  (∀ sign ν, (∀ μ, μ < ν → (Q.core.tree.array sign).coeff μ = 0) →
    (∀ μ, μ < ν → (Z.tree.array sign).coeff μ = 0) ∧
    (Z.tree.array sign).coeff ν = G.ordinary.pullback ((Q.core.tree.array sign).coeff ν))

section Slots

variable {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
  {L : OldImplicitTailLibrary S tails basis} {T : ImplicitTailAtlases L G}
  {K : ImplicitGraphPacketAtlases T}

/-- A slot represented by the library reads the frame of the graph, the old values and the
old leading germ. Source: `04-calculus.tex:905–953,1068–1105`. -/
theorem graphSlot.pulled {Q : RealPacketField Tag F (n + q) (Fin.append b u)}
    {Z : PacketCore G.Lift F n b} (h : graphSlot K Q Z) : PulledSlot G Q Z where
  central := h.2.1
  background sign band l := by
    rw [Z.background_raw_identity, h.2.2.1, ← K.context.background_raw_identity]
    exact K.background_to sign band l
  logarithm sign band l := by
    rw [h.2.2.2.1]
    exact K.logarithm_to sign band l
  lift := h.2.2.2.2.1.trans K.lift
  room := h.2.2.2.2.2.1.subset.trans K.real_subset
  cofinal O := by
    obtain ⟨O', fit, targets⟩ := K.cofinal O
    refine ⟨O', fit, fun t => ?_⟩
    rw [h.2.2.2.2.2.1]
    exact targets t
  forget := h.2.2.2.2.2.2.1
  real := h.2.2.2.2.2.2.2.1
  zero := h.2.2.2.2.2.2.2.2.1
  leading := h.2.2.2.2.2.2.2.2.2

/-- The slots of one library have the frame of its context. -/
theorem sharedFrame_of_graphSlots {s : ℕ} [NeZero s]
    {X : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)} {Z : Fin s → PacketCore G.Lift F n b}
    (slots : ∀ i, graphSlot K (X i) (Z i)) : SharedFrame Z := fun i =>
  ⟨(slots i).2.2.1.trans (slots 0).2.2.1.symm, (slots i).2.2.2.1.trans (slots 0).2.2.2.1.symm,
    (slots i).2.2.2.2.2.1.trans (slots 0).2.2.2.2.2.1.symm⟩

end Slots

#print axioms graphSlot.pulled
#print axioms sharedFrame_of_graphSlots

end Hilbert16.CleanRoom.Stage
