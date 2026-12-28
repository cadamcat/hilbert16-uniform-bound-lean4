import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawGrowth
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Request-dependent growth of frame polynomials

Source: 03-separation.tex:93–103; 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Growth uses each input label on the same region as the output.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–313. -/
def frameRawGrowthRequest (A : PacketTuple C s) (p : PacketPolynomial s)
    (L : PacketRequest m n k b) : PacketRequest m n k b :=
  { L with
    labels := L.labels ∪ polySourceLabels A p L
    domainUses := L.domainUses ++ polySourceDomainUses A p L.domainUses }

/-- Raw growth reads the selected input prefix at the original use's
owner, so a held growth request uses only its paid inputs. -/
theorem frameRawGrowthRequest_heldItemsCovered (A : PacketTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (frameRawGrowthRequest A p R) (frameRawGrowthRequest A p Q) := by
  classical
  refine ⟨?_, ?_, kept.normalizations, ?_, kept.earlierTransitions⟩
  · intro j held x asked touches
    rcases Finset.mem_union.mp asked with literal | mapped
    · exact Finset.mem_union_left _ (kept.labels j held x literal touches)
    · obtain ⟨key, listed, raw⟩ := Finset.mem_biUnion.mp mapped
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp raw
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨key, kept.labels j held key listed touches, Finset.mem_image_of_mem _ hβ⟩)
  · intro j held u asked touches
    rcases List.mem_append.mp asked with literal | mapped
    · exact List.mem_append_left _ (kept.uses j held u literal touches)
    · obtain ⟨v, original, used⟩ := List.mem_flatMap.mp mapped
      have same : u.owner = v.owner ∧ u.region = v.region := by
        split at used
        · exact (List.not_mem_nil used).elim
        · obtain ⟨β, _, rfl⟩ := List.mem_map.mp used
          exact ⟨rfl, rfl⟩
      rw [same.1, same.2] at touches
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨v, kept.uses j held v original touches, used⟩)
  · intro j held t transition before fresh
    exact Finset.mem_union_left _ (kept.transitions j held t transition before fresh)

#print axioms frameRawGrowthRequest_heldItemsCovered

/-- The source-label growth request depends only on the request's growth shape. -/
theorem frameRawGrowthRequest_sameShape (A : PacketTuple C s) (p : PacketPolynomial s)
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    (frameRawGrowthRequest A p L).SameGrowthShape (frameRawGrowthRequest A p L') := by
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2⟩
  · simp only [frameRawGrowthRequest, polySourceLabels, h.1]
  · simp only [frameRawGrowthRequest, h.2.1]

/-- Source labels of a smaller request are already present on the input overlay. -/
theorem frameRawGrowthRequest_refines (A : PacketTuple C s) (p : PacketPolynomial s)
    {R X O L : PacketRequest m n k b}
    (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
    (hL : L.Refines (R.frameOverlay O)) :
    (frameRawGrowthRequest A p L).Refines (X.frameOverlay O) := by
  have hRX : R.Refines X := ((polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  have hLX := hL.trans (PacketRequest.frameOverlay_mono_left O hRX)
  refine ⟨Finset.union_subset hLX.1 ?_, hLX.2.1, hLX.2.2.1, ?_, hLX.2.2.2.2⟩
  · intro a ha
    apply hsrc.1
    exact Finset.mem_union_right _
      (polySourceLabels_mono A p (polyTransitionClosure_refines A p R).1
        (polySourceLabels_mono A p hL.1 ha))
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hLX.2.2.2.1 v h
    apply hsrc.2.2.2.1
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (polySourceDomainUses_mono A p
        (fun u hu => (polyTransitionClosure_refines A p R).2.2.2.1 u (hL.2.2.2.1 u hu)) v h)))

/-- The prescribed input constants at the source-label request. -/
def framePolyInputGrowth (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (L : PacketRequest m n k b) : ℝ :=
  ∑ e : Fin s, |G e (frameRawGrowthRequest A p L)|

/-- The finite count includes all main occurrences before the
input growth constants are read.
Source: 04-calculus.tex:46–77,95–109,245–313,407–429. -/
def framePolyGrowthBound (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (L : PacketRequest m n k b) : ℝ :=
  polyGrowthConst A p (polyGrowthLabels L) L.derivatives (framePolyInputGrowth A p G L) 1 + |G₀ L| + 1

theorem framePolyGrowthBound_positive (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (L : PacketRequest m n k b) : 0 < framePolyGrowthBound A p G G₀ L := by
  have := polyGrowthConst_nonneg A p (polyGrowthLabels L) L.derivatives (framePolyInputGrowth A p G L) one_pos
  have := abs_nonneg (G₀ L)
  dsimp [framePolyGrowthBound]
  linarith

/-- Shape-invariant prescribed growth gives shape-invariant polynomial growth. -/
theorem framePolyGrowthBound_sameShape (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ)
    (hG : ∀ e (L L' : PacketRequest m n k b), L.SameGrowthShape L' → G e L = G e L')
    (G₀ : PacketRequest m n k b → ℝ)
    (hG₀ : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → G₀ L = G₀ L')
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    framePolyGrowthBound A p G G₀ L = framePolyGrowthBound A p G G₀ L' := by
  have hin : framePolyInputGrowth A p G L = framePolyInputGrowth A p G L' := by
    apply Finset.sum_congr rfl
    intro e _
    exact congrArg abs (hG e _ _ (frameRawGrowthRequest_sameShape A p h))
  unfold framePolyGrowthBound
  simp only [polyGrowthLabels, h.1, h.2.1, h.2.2.2, hin, hG₀ L L' h]

end Hilbert16.FramePolynomial
