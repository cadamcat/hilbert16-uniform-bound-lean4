import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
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
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroLeafAt
import Hilbert16.CleanRoom.Calculus.ZeroLeafFamily
import Hilbert16.CleanRoom.Calculus.ZeroLeafNested
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The value leaf of one family from the certificate, at numbers read from the chain

The forms `zeroSubtreeChildValueDecayInnerPast_of_certifiedThrough` and `zeroSubtreeChildValueDecayInnerPast_of_nested`
at a given angle `θ₁`, weight `A₁` and rate `c₀` which bound the lower angle bounds, the bounds of the side weights and
the precisions of the upgrades of every zero-leaf chain on the certified families at `R₀`. The chain starts at the
certified family of `R₀`, the answer to `L₀` fixed before the requests, not at the family read; only the constant and
the threshold are chosen with the family.
Source: `03-separation.tex:40–56,91–112,1065–1116,1336–1427`; `04-calculus.tex:494–532,541–557`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- **The value leaf of one family from the certificate through points, at numbers read from the chain.** As
`zeroSubtreeChildValueDecayInnerPast_of_certifiedThrough`, at an angle `θ₁`, a weight `A₁` and a rate `c₀` bounding the
numbers of every upgrade of every zero-leaf chain on the certified families at `R₀` (`R₀` the answer to `L₀`, fixed
before the requests): one level `q` serves the family with the constant `q + 1` at `θ₁`, `A₁` and `c₀`. -/
theorem zeroSubtreeChildValueDecayInnerPast_at_of_certifiedThrough (D : PacketData C)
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
        (_hp : t.band.val + 1 < m) (_hzero : t.prefixValues = 0) (Lc θ₁ A₁ c₀ : ℝ)
        (_rootItems : ∀ U, PacketRequest.NewItemDomain C R₀
          (firstLeafRootRequest F R₀ (exponentCoordinates m 0)) U → closure R₀.ordinary.larger ⊆ U)
        (_fits : ∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
          R'.ordinary.larger ⊆ R₀.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m 0 p ∨
            c ∈ earlierChildSet C p (exponentCoordinates m 0) (exponentCoordinates m 0 p)) →
            ∀ ε (hε : 0 < ε), OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε) ∧
              BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε))
        (_reads : ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (c : ℝ)
          (U : UniformChildUpgrade (chain.node t.band) c),
          (∀ q, ((U.upgrade q).selected.geometry.room t.sign t.band).domain ⊆
              ((S.family.test q).geometry.room t.sign t.band).domain ∧
            ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room t.sign t.band).domain,
              ((U.upgrade q).selected.geometry.determination t.sign t.band).logarithm l w =
                ((S.family.test q).geometry.determination t.sign t.band).logarithm l w) ∧
          (∃ e : ℝ, ∀ q, (U.upgrade q).selected.geometry.epsilon t.band ≤ e) ∧
          ∃ L : ℝ, ∀ q u, (S.family.test q).workingAnchor + Lc ≤ u → L ≤ u →
            (∀ l, L ≤ (S.family.test q).path.rate l u) → (∀ l, L ≤ (S.family.test q).path.referenceLog l u) →
            (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.referenceLog l u -
              (S.family.test q).path.referenceLog l' u) →
            (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.rate l u - (S.family.test q).path.rate l' u) →
            ((chain.node t.band).member q).test.geometry.commonStart < u ∧
              (U.upgrade q).far.threshold.Ready ((chain.node t.band).member q).test.path u)
        (_numbers : ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (c : ℝ)
          (U : UniformChildUpgrade (chain.node t.band) c),
          θ₁ ≤ U.epsilon / 2 ∧ max U.selectedBound 1 + 3 ≤ A₁ ∧ c₀ ≤ U.precision),
      ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPast A E t (B.transition t ht).truncation.terms
        θ₁ A₁ c₀ ((q : ℝ) + 1) (leafThreshold B.threshold q) (Dfix + 2 * max Lc 0) := by
  obtain ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, hW⟩ := hCT L₀ hL₀
  refine ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, ?_⟩
  intro W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B t ht hp hzero Lc θ₁ A₁ c₀ rootItems fits reads numbers
  obtain ⟨K, H, hKH⟩ := hW W hj1 hj2 hs hε hNW ι A (fun i => (E i).lift) controls hctrl hcarry hlift
  refine zeroSubtreeChildValueDecayInnerPast_at_of_chain_reads D positive paired successors hjoin rootItems fits A E B
    ht hp hzero (Dfix + 2 * max Lc 0) Lc θ₁ A₁ c₀ ?_ reads numbers
  intro i z h1 h2 h3 h4 h5
  obtain ⟨ψ, S, hψ, hc, -, -, hWS, hanch, hLc, hcl⟩ := hKH Lc t.sign t.band i z h1 h2 h3 h4 h5
  exact ⟨ψ, S, hψ, hc, ⟨K, H, side, hWS⟩, hanch, hLc, hcl⟩

/-- **The value leaf of one family from the certificate and nested rooms of the chain, at numbers read from the
chain.** As `zeroSubtreeChildValueDecayInnerPast_at_of_certifiedThrough`, with `NestedChainReads` at the band. -/
theorem zeroSubtreeChildValueDecayInnerPast_at_of_nested (D : PacketData C)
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
        (_hp : t.band.val + 1 < m) (_hzero : t.prefixValues = 0) (Lc θ₁ A₁ c₀ : ℝ)
        (_rootItems : ∀ U, PacketRequest.NewItemDomain C R₀
          (firstLeafRootRequest F R₀ (exponentCoordinates m 0)) U → closure R₀.ordinary.larger ⊆ U)
        (_fits : ∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
          R'.ordinary.larger ⊆ R₀.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m 0 p ∨
            c ∈ earlierChildSet C p (exponentCoordinates m 0) (exponentCoordinates m 0 p)) →
            ∀ ε (hε : 0 < ε), OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε) ∧
              BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε))
        (_reads : NestedChainReads D R₀ t.sign t.band Lc)
        (_numbers : ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (c : ℝ)
          (U : UniformChildUpgrade (chain.node t.band) c),
          θ₁ ≤ U.epsilon / 2 ∧ max U.selectedBound 1 + 3 ≤ A₁ ∧ c₀ ≤ U.precision),
      ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPast A E t (B.transition t ht).truncation.terms
        θ₁ A₁ c₀ ((q : ℝ) + 1) (leafThreshold B.threshold q) (Dfix + 2 * max Lc 0) := by
  obtain ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, hW⟩ :=
    zeroSubtreeChildValueDecayInnerPast_at_of_certifiedThrough D mark hCT positive paired successors L₀ hL₀
  refine ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, ?_⟩
  intro W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B t ht hp hzero Lc θ₁ A₁ c₀ rootItems fits reads numbers
  exact hW W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B ht hp hzero Lc θ₁ A₁ c₀ rootItems fits reads.reads
    numbers

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPast_at_of_certifiedThrough
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPast_at_of_nested
