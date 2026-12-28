import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BoundedWordStrips
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.PathCalibrationWindow
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.Separation.SuccessorFamilies
/-! # Joint certified word families on a bounded ordinary strip -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} (hm : 0 < m)

/-- Choose one joinless base request for all words up to the given length.
On the selected subsequence the word families keep the tests, marked inputs and bounded strips of
the certified base family. Source: `03-separation.tex:91–112,1211–1299`; `04-calculus.tex:46–57,245–313`. -/
theorem certifiedBoundedThrough_words (C : PacketCore Tag F n b) (D : PacketData C)
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} (h : CertifiedBoundedThrough D mark) (N : ℕ) (L₀ : PacketRequest m n k b)
    (hL₀ : L₀.retainedJoins = ∅) :
    ∃ (R₀ : PacketRequest m n k b) (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (width : ℝ),
      IsOpen U ∧ (fun j => (b j : ℂ)) ∈ U ∧ (∀ j, 0 < θ j) ∧ R₀.retainedJoins = ∅ ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        L₀.Refines (wordRequest hm C D R₀ w L₀) ∧ (wordRequest hm C D R₀ w L₀).retainedJoins = ∅) ∧
      ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
        (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ U →
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag) (controls : FamilyControls m),
        A.WithinWindowControls controls → D.carrier.Carries A → (∀ i, lift i = mark (A.test i).path.freeLog) →
        ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
        ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
          (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
          (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
          (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max Lc 0) ≤ (z q).re) →
          (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
            ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
          ∃ (ψ : ℕ → ℕ) (S₀ : Hilbert16.Separation.ControlledHistoryFamily D R₀), StrictMono ψ ∧
            ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
            ∃ S : Hilbert16.Separation.ControlledHistoryFamily (retainedWordPacket hm C D w).2 (wordRequest hm C D R₀ w L₀),
              (retainedWordPacket hm C D w).2.uniform_forward_anchors.certified (wordRequest hm C D R₀ w L₀) S ∧
              S.GrowthAt (wordRequest hm C D R₀ w L₀) (retainedWordPacket hm C D w).2.uniform_forward_anchors.growthBound ∧
              BoundedTestStrips S.family.test ∧ WithinControls S.family K H side ∧
              (∀ q, CertifiedPathWindow (A.test (i (ψ q))) (S.family.test q)) ∧
              (∀ q, (S.family.test q).workingAnchor - (wordRequest hm C D R₀ w L₀).backstep + Lc ≤ (z (ψ q)).re) ∧
              (∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q) sign j
                (z (ψ q))) ∧
              ∀ q, SameTests (S.family.test q) (S₀.family.test q) := by
  classical
  let words : List (List (ComplexDerivativeSlot (n + k))) := (Hilbert16.OrdinaryPacketPackages.wordsUpTo N).toList
  have inB : ∀ l : List (List (ComplexDerivativeSlot (n + k))), ∀ w ∈ l,
      (wordBase hm C D w L₀).Refines (l.foldr (fun w acc => unionReq (wordBase hm C D w L₀) acc) L₀) := by
    intro l
    induction l with
    | nil => intro w hw; exact absurd hw List.not_mem_nil
    | cons x xs ih =>
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact unionReq_refines_left _ _
      · exact (ih w hw).trans (unionReq_refines_right _ _)
  have joinsL : ∀ l : List (List (ComplexDerivativeSlot (n + k))),
      (l.foldr (fun w acc => unionReq (wordBase hm C D w L₀) acc) L₀).retainedJoins = ∅ := by
    intro l
    induction l with
    | nil => exact hL₀
    | cons x xs ih =>
      show (wordBase hm C D x L₀).retainedJoins ∪ (xs.foldr (fun w acc => unionReq (wordBase hm C D w L₀) acc) L₀).retainedJoins = ∅
      rw [wordBase_joins hm C D x L₀ hL₀, ih]
      exact Finset.empty_union _
  obtain ⟨R₀, U, jets, side, θ, width, Uopen, Umem, θ0, hBR, joins₀, clause⟩ := h _ (joinsL words)
  have base (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ N) : (wordBase hm C D w L₀).Refines R₀ :=
    (inB words w (Finset.mem_toList.mpr (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr hw))).trans hBR
  refine ⟨R₀, U, jets, side, θ, width, Uopen, Umem, θ0, joins₀, fun w hw => wordRequest_props hm C D joins₀ w L₀ (base w hw),
    fun W jetW taylorW sideW epsW boxes ι A lift controls withinA carries marks => ?_⟩
  obtain ⟨Kc, Hc, points⟩ := clause W jetW taylorW sideW epsW boxes ι A lift controls withinA carries marks
  refine ⟨Kc, Hc, fun Lc sign j i z inRoom height below recede far => ?_⟩
  obtain ⟨ψ, S₀, mono, cert, growth, strip, within, anchored, behind, clauses⟩ :=
    points Lc sign j i z inRoom height below recede far
  refine ⟨ψ, S₀, mono, fun w hw => ?_⟩
  obtain ⟨S, certS, growthS, fol⟩ := exists_wordFamily hm C D joins₀ S₀ cert growth w L₀ (base w hw) hL₀
  have back := wordRequest_backstep hm C D R₀ w L₀
  have atCut (q : ℕ) : (S.family.test q).workingAnchor - (wordRequest hm C D R₀ w L₀).backstep =
      (S₀.family.test q).workingAnchor - R₀.backstep := by
    rw [(fol.same q).2.1, back]
  refine ⟨S, certS, growthS, fol.boundedTestStrips back.le strip, fol.within _ _ _ within,
    fun q => ?_, fun q => (atCut q).symm ▸ behind q, fun q => fol.clauses (clauses q), fol.same⟩
  have shared := anchored q
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(fol.same q).1]; exact shared.free_log
  · rw [(fol.same q).1]; exact shared.anchor_le
  · rw [(fol.same q).1]; exact shared.anchor_shift
  · obtain ⟨u, tuning, ih, oh⟩ := shared.calibration
    refine ⟨u, tuning, ih, ?_⟩
    rw [(fol.same q).1, atCut q]
    exact oh

#print axioms certifiedBoundedThrough_words

end Hilbert16.CleanRoom.JointGrowth
