import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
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
import Hilbert16.CleanRoom.Calculus.ZeroLeafAtCertified
import Hilbert16.CleanRoom.Calculus.ZeroLeafFamily
import Hilbert16.CleanRoom.Calculus.ZeroLeafNested
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The value leaf with every read fixed before the requests

`zeroSubtreeChildValueDecayInnerPast_at_of_nested` with its reads moved in front of the requests. The room of `R₀` in the
item domains of the root request, its fits, the nested reads at a distance `Lc` and the numbers `θ₁`, `A₁`, `c₀` of the
chains are statements about `R₀`, the answer to `L₀`, and the zero-leaf chains on its certified families only, at every
side and band. So they are taken once after `R₀`, before any request, family or transition, and the distance from the cut
`Dfix + 2 max Lc 0` and the numbers are then fixed before the request of the family read.
Source: `03-separation.tex:91–112,1065–1116,1336–1427`; `04-calculus.tex:494–532,541–557`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- **The value leaf of one family with its reads before the requests.** For a datum certified through points, every
joinless request has a joinless refinement `R₀` and a width `Dfix` such that, for every distance `Lc` and numbers `θ₁`,
`A₁`, `c₀` at which `R₀` and the zero-leaf chains on its certified families meet the reads at every side and band, every
later request within the bounds of the certificate and every carried family within controls whose lifts are the marks of
their free logarithms has, at every zero-prefix transition before the last band, the value leaf on the inner part at
`θ₁` and `A₁` at the rate `c₀`, past `Dfix + 2 max Lc 0`, with the constant `q + 1` and threshold of one level `q`. -/
theorem zeroSubtreeChildValueDecayInnerPast_before (D : PacketData C)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (hCT : CertifiedThrough D mark)
    (positive : C.tree.array.IsPositive) (paired : ∃ sign, (C.tree.array sign).coeff 0 ≠ 0)
    (successors : PacketSuccessorFamilies D) (L₀ : PacketRequest m n k b) (hL₀ : L₀.retainedJoins = ∅) :
    ∃ (R₀ : PacketRequest m n k b) (N : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ),
      IsOpen N ∧ (fun j => (b j : ℂ)) ∈ N ∧ (∀ j, 0 < θ j) ∧ L₀.Refines R₀ ∧ R₀.retainedJoins = ∅ ∧
      ∀ (Lc θ₁ A₁ c₀ : ℝ),
        (∀ U, PacketRequest.NewItemDomain C R₀
          (firstLeafRootRequest F R₀ (exponentCoordinates m 0)) U → closure R₀.ordinary.larger ⊆ U) →
        (∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
          R'.ordinary.larger ⊆ R₀.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m 0 p ∨
            c ∈ earlierChildSet C p (exponentCoordinates m 0) (exponentCoordinates m 0 p)) →
            ∀ ε (hε : 0 < ε), OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε) ∧
              BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε)) →
        (∀ sign (p : Fin m), NestedChainReads D R₀ sign p Lc) →
        (∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (p : Fin m) (c : ℝ)
          (U : UniformChildUpgrade (chain.node p) c),
          θ₁ ≤ U.epsilon / 2 ∧ max U.selectedBound 1 + 3 ≤ A₁ ∧ c₀ ≤ U.precision) →
      ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
        (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ N →
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
        (controls : FamilyControls m), A.WithinControls controls → D.carrier.Carries A →
        (∀ i, (E i).lift = mark (A.test i).path.freeLog) →
      ∀ (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ W.transitions),
        t.band.val + 1 < m → t.prefixValues = 0 →
      ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPast A E t (B.transition t ht).truncation.terms
        θ₁ A₁ c₀ ((q : ℝ) + 1) (leafThreshold B.threshold q) (Dfix + 2 * max Lc 0) := by
  obtain ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, hW⟩ :=
    zeroSubtreeChildValueDecayInnerPast_at_of_nested D mark hCT positive paired successors L₀ hL₀
  refine ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, ?_⟩
  intro Lc θ₁ A₁ c₀ rootItems fits reads numbers W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B t ht hp hzero
  exact hW W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B ht hp hzero Lc θ₁ A₁ c₀ rootItems fits
    (reads t.sign t.band) (fun S chain c U => numbers S chain t.band c U)

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPast_before
