import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.BoundedOutputCut
import Hilbert16.CleanRoom.Tools.BoundsJacobian
import Hilbert16.CleanRoom.Tools.ChainCompositeJacobian
import Hilbert16.CleanRoom.Tools.ChainLiftJacobian
import Hilbert16.CleanRoom.Tools.CompositeLayout
import Hilbert16.CleanRoom.Tools.LayoutAlongCut
import Hilbert16.CleanRoom.Tools.MeasuredMemberCut
import Hilbert16.CleanRoom.Tools.MemberAlongCut
import Hilbert16.CleanRoom.Tools.SegmentFreeForward
/-! # The inverse Jacobian bound of a member read through a chain, assembled

A member read through a chain after a smaller member has an inverse Jacobian
bound at its anchor from three bounds: the inverse bound of the chain square,
which the lift gives in its own scale and which passes to a smaller scale
below a power of it; the inverse bound of the smaller member, which a selected
product cut of its final chart keeps at the selected times; and the forward
bound of the old chart of the smaller member, which the segment gives with
power zero.
Source: `05-elimination.tex:84–98,184–200,383–400,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- An inverse bound at a scale gives one at a smaller scale below a power of
it, with the loss multiplied by the power. -/
theorem inverse_bound_of_scale {p q : ℕ → Prop} {f : ℕ → ℝ} {ρ η : ℕ → ℝ} {ℓ s : ℕ}
    (h : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop, p t ∧ q t ∧ f t ≤ K * (ρ t ^ ℓ)⁻¹) {c : ℝ} (hc : 0 < c)
    (le : ∀ᶠ t in atTop, 0 < η t ∧ c * η t ^ s ≤ ρ t) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop, p t ∧ q t ∧ f t ≤ K * (η t ^ (s * ℓ))⁻¹ := by
  obtain ⟨K, hK, ev⟩ := h
  refine ⟨K * (c ^ ℓ)⁻¹, by positivity, ?_⟩
  filter_upwards [ev, le] with t ht hl
  refine ⟨ht.1, ht.2.1, ht.2.2.trans ?_⟩
  have step := inv_pow_le_of_scale (ℓ := ℓ) hc hl.1 hl.2
  calc K * (ρ t ^ ℓ)⁻¹ ≤ K * ((c ^ ℓ)⁻¹ * (η t ^ (s * ℓ))⁻¹) := mul_le_mul_of_nonneg_left step hK.le
    _ = K * (c ^ ℓ)⁻¹ * (η t ^ (s * ℓ))⁻¹ := by ring

namespace Layout

/-- A selected product cut of the final chart keeps the inverse Jacobian bound
at the anchor, at the selected times. -/
theorem JacobianBound.readingCut (calculus : Packages.FormulaPacketClosure source)
    {X I E : Endpoint source} {S : Segment X I E} {e r : ℕ} {L : Layout S e r} {η : ℕ → ℝ} {v : ℕ}
    (h : L.JacobianBound id L.anchor η v) {t : ℕ → ℕ} (ht : StrictMono t)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (t a) ∈ productSet U W) :
    (L.readingCut calculus ht cut points).JacobianBound id (L.readingCut calculus ht cut points).anchor
      (η ∘ t) v := by
  obtain ⟨K, hK, ev⟩ := h
  have clock (a : ℕ) : (S.extend (E.readingSegment ht cut points)).index a = S.index (t a) :=
    congrFun (S.readingCut_index ht cut points) a
  have square (a : ℕ) : (L.readingCut calculus ht cut points).square a = L.square (t a) :=
    L.alongCut_square _ (Segment.readingCut_sameInputs ht cut points) rfl (S.readingCut_shape ht cut points)
      (fun i j eq => S.boundedOutput_readingCut calculus ht cut points (L.bounded_records i j eq)) a (t a) (clock a)
  have anchor (a : ℕ) : (L.readingCut calculus ht cut points).anchor a = L.anchor (t a) := by
    funext i
    rfl
  refine ⟨K, hK, ?_⟩
  filter_upwards [ht.tendsto_atTop.eventually ev] with a ha
  simp only [id, Function.comp_apply]
  rw [square a, anchor a]
  exact ha

end Layout

section chain

variable {X J₁ D K E : Endpoint source} {V : Segment X J₁ E} {S : Segment D K E} {e r r' : ℕ}

/-- The old chart of a segment moves its physical output boundedly in every
direction at the anchors: the forward bound with power zero. -/
theorem Segment.forward_power_zero (S : Segment D K E) (η : ℕ → ℝ) (support : Space (E.n + E.k) → Prop) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop, ∀ y : Space (E.n + E.k), support y →
      ‖fderiv ℝ (fun x => D.field.ordinaryInput (S.input x)) (E.anchors.point t) y‖ ≤
        K * (η t ^ 0)⁻¹ * ‖y‖ := by
  obtain ⟨K, hK, ev⟩ := S.forward_bounded
  refine ⟨K, hK, ev.mono fun t ht y _ => ?_⟩
  rw [pow_zero, inv_one, mul_one]
  exact ht y

set_option maxHeartbeats 4000000 in
/-- The inverse Jacobian bound of a member read through a chain after a
smaller member, from the inverse bound of the chain square in a scale above a
power of the member scale and the inverse bound of the smaller member. -/
theorem Layout.composite_jacobianBound (M : Layout V e r) (hitsV : V.Hits) (hitsS : S.Hits)
    (L' : Layout S e r') (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k)) (φ : Fin X.k → Fin D.k)
    (Qfree : ∀ j, Q (Fin.natAdd X.n j) = Fin.natAdd D.n (φ j))
    (perm : M.perm = (insertBijection e Q).trans L'.perm)
    (oldV : ∀ j, V.oldFree j = S.oldFree (φ j)) (Θ : Space (D.n + D.k) → Space (X.n + X.k))
    (map : ∀ x ∈ E.field.core.realDomain, V.input x = Θ (S.input x))
    (η : ℕ → ℝ) (unit : ∀ᶠ t in atTop, 0 < η t ∧ η t ≤ 1) {ρ : ℕ → ℝ} {ℓ s v : ℕ}
    (upper : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
      DifferentiableAt ℝ (chainSquare M Q Θ t) (chainThrough S M Q t (M.anchor t)) ∧
      (fderiv ℝ (chainSquare M Q Θ t) (chainThrough S M Q t (M.anchor t))).IsInvertible ∧
      ‖(fderiv ℝ (chainSquare M Q Θ t) (chainThrough S M Q t (M.anchor t))).inverse‖ ≤ K * (ρ t ^ ℓ)⁻¹)
    {c : ℝ} (hc : 0 < c) (scale : ∀ᶠ t in atTop, 0 < η t ∧ c * η t ^ s ≤ ρ t)
    (lower : L'.JacobianBound id L'.anchor η v) :
    M.JacobianBound id M.anchor η (s * ℓ + v + 0) :=
  M.chain_composite_jacobian hitsV hitsS L' Q φ Qfree perm oldV Θ map η unit
    (inverse_bound_of_scale upper hc scale) lower
    (S.forward_power_zero η _)

end chain

#print axioms inverse_bound_of_scale
#print axioms Layout.JacobianBound.readingCut
#print axioms Segment.forward_power_zero
#print axioms Layout.composite_jacobianBound

end Hilbert16.CleanRoom
