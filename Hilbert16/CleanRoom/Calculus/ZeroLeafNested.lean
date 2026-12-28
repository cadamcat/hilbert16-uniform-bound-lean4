import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.SelectedKeeps
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.ZeroLeafCertified
import Hilbert16.CleanRoom.Calculus.ZeroLeafFamily
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The value leaf of one family from nested rooms of the chain

The value leaf of `zeroSubtreeChildValueDecayInnerPast_of_certifiedThrough` with the nesting read in its reduced form:
for every zero-leaf chain on a certified family at `R₀` and every upgrade at the band, the selected room of the band
lies in the certified test's room and the contour state has the lift of the member (then the selected geometry has the
certified test's logarithms on its room, `UniformChildUpgrade.keeps_logs`), the selected angles at the band are bounded,
and the member's start and the upgrade's far threshold are passed `Lc` past the certified anchors and far out.
Source: `03-separation.tex:91–112,1065–1116,1336–1427`; `04-calculus.tex:494–532`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The reads of the value leaf on the zero-leaf chains at a band, with the nesting in its reduced form. -/
def NestedChainReads (D : PacketData C) (R₀ : PacketRequest m n k b) (sign : Bool) (p : Fin m) (Lc : ℝ) : Prop :=
  ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (c : ℝ)
    (U : UniformChildUpgrade (chain.node p) c),
    (∀ q, ((U.upgrade q).selected.geometry.room sign p).domain ⊆ ((S.family.test q).geometry.room sign p).domain ∧
      ((D.pathSupply.state (U.upgrade q).contourHistory).evaluation ()).lift =
        (((chain.node p).member q).evaluation ()).lift) ∧
    (∃ e : ℝ, ∀ q, (U.upgrade q).selected.geometry.epsilon p ≤ e) ∧
    ∃ L : ℝ, ∀ q u, (S.family.test q).workingAnchor + Lc ≤ u → L ≤ u →
      (∀ l, L ≤ (S.family.test q).path.rate l u) → (∀ l, L ≤ (S.family.test q).path.referenceLog l u) →
      (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.referenceLog l u -
        (S.family.test q).path.referenceLog l' u) →
      (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.rate l u - (S.family.test q).path.rate l' u) →
      ((chain.node p).member q).test.geometry.commonStart < u ∧
        (U.upgrade q).far.threshold.Ready ((chain.node p).member q).test.path u

/-- The reduced reads give the reads of `zeroSubtreeChildValueDecayInnerPast_of_chain_reads`. -/
theorem NestedChainReads.reads {D : PacketData C} {R₀ : PacketRequest m n k b} {sign : Bool} {p : Fin m} {Lc : ℝ}
    (h : NestedChainReads D R₀ sign p Lc) :
    ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (c : ℝ)
      (U : UniformChildUpgrade (chain.node p) c),
      (∀ q, ((U.upgrade q).selected.geometry.room sign p).domain ⊆
          ((S.family.test q).geometry.room sign p).domain ∧
        ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room sign p).domain,
          ((U.upgrade q).selected.geometry.determination sign p).logarithm l w =
            ((S.family.test q).geometry.determination sign p).logarithm l w) ∧
      (∃ e : ℝ, ∀ q, (U.upgrade q).selected.geometry.epsilon p ≤ e) ∧
      ∃ L : ℝ, ∀ q u, (S.family.test q).workingAnchor + Lc ≤ u → L ≤ u →
        (∀ l, L ≤ (S.family.test q).path.rate l u) → (∀ l, L ≤ (S.family.test q).path.referenceLog l u) →
        (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.referenceLog l u -
          (S.family.test q).path.referenceLog l' u) →
        (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.rate l u - (S.family.test q).path.rate l' u) →
        ((chain.node p).member q).test.geometry.commonStart < u ∧
          (U.upgrade q).far.threshold.Ready ((chain.node p).member q).test.path u := by
  intro S chain c U
  obtain ⟨hk, he, hL⟩ := h S chain c U
  refine ⟨fun q => ⟨(hk q).1, UniformChildUpgrade.keeps_logs chain p U q sign (hk q).1 (hk q).2⟩, he, hL⟩

/-- **The value leaf of one family from the certificate and nested rooms of the chain.** As
`zeroSubtreeChildValueDecayInnerPast_of_certifiedThrough`, with `NestedChainReads` at the band. -/
theorem zeroSubtreeChildValueDecayInnerPast_of_nested (D : PacketData C)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (hCT : CertifiedThrough D mark)
    (positive : C.tree.array.IsPositive) (paired : ∃ sign, (C.tree.array sign).coeff 0 ≠ 0)
    (successors : PacketSuccessorFamilies D) (L₀ : PacketRequest m n k b) (hL₀ : L₀.retainedJoins = ∅) :
    ∃ (R₀ : PacketRequest m n k b) (N : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ),
      IsOpen N ∧ (fun j => (b j : ℂ)) ∈ N ∧ (∀ j, 0 < θ j) ∧ L₀.Refines R₀ ∧ R₀.retainedJoins = ∅ ∧
      ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
        (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ N →
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
        (controls : FamilyControls m), A.WithinControls controls → D.carrier.Carries A →
        (∀ i, (E i).lift = mark (A.test i).path.freeLog) →
      ∀ (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ W.transitions)
        (_hp : t.band.val + 1 < m) (_hzero : t.prefixValues = 0) (Lc : ℝ)
        (_rootItems : ∀ U, PacketRequest.NewItemDomain C R₀
          (firstLeafRootRequest F R₀ (exponentCoordinates m 0)) U → closure R₀.ordinary.larger ⊆ U)
        (_fits : ∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
          R'.ordinary.larger ⊆ R₀.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m 0 p ∨
            c ∈ earlierChildSet C p (exponentCoordinates m 0) (exponentCoordinates m 0 p)) →
            ∀ ε (hε : 0 < ε), OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε) ∧
              BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε))
        (_reads : NestedChainReads D R₀ t.sign t.band Lc),
      ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPast A E t (B.transition t ht).truncation.terms
        (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) (leafThreshold B.threshold q)
        (Dfix + 2 * max Lc 0) := by
  obtain ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, hW⟩ :=
    zeroSubtreeChildValueDecayInnerPast_of_certifiedThrough D mark hCT positive paired successors L₀ hL₀
  refine ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, ?_⟩
  intro W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B t ht hp hzero Lc rootItems fits reads
  exact hW W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B ht hp hzero Lc rootItems fits reads.reads

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.NestedChainReads
#print axioms Hilbert16.CleanRoom.Cleanup.NestedChainReads.reads
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPast_of_nested
