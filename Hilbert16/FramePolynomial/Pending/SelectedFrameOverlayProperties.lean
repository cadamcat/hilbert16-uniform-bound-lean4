import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Plan
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
/-!
# Certificates and ordinary profiles on a frame overlay

Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:34–77,704–790.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- For the certificate use the given source family, ImageAlong and source
certificate; restrict the supplied refinement growth along GrowthExtension.refines.
For GrowthAt compose that refinement with hR₀. Rewrite hfamily under each
remaining predicate: frameOverlay keeps the source backstep and jet order;
weaken copies paths, geometry and ordinary domain/value. Keep the same scalar
tests, centers and all-order Taylor, full-real and initial-room witnesses. -/
/-- A selected image on the same weakened family keeps the source's ordinary
properties and transports its certificate, with growth on the family and its
actual member states. No exactness of the source states is required.
Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:34–77,704–790. -/
theorem frameSelectedFrameOverlay_properties
    {C : PacketCore Tag F n b} {P : PacketCore Tag' F n b}
    {plan : ∀ K, PlannedPacketRequest C K} {plan' : ∀ K, PlannedPacketRequest P K}
    {V : PacketAvailability C plan} {V' : PacketAvailability P plan'}
    (U : UniformForwardAnchorProduction C plan V) (base : V'.History → V.History)
    {c : ℝ} (g : PacketRequest m n k b → ℝ)
    {R O : PacketRequest m n k b} (hRO : R.Refines O)
    (S : SelectedHistoryFamily V U.rateConstant O)
    (S' : SelectedHistoryFamily V' c (R.frameOverlay O))
    (hfamily : S'.family =
      S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
    (himage : S.ImageAlong base S')
    (hgrowth : ∀ J : PacketRequest m n k b, J.Refines (R.frameOverlay O) →
      PacketLabelGrowth S'.family S'.evaluation J (g J) ∧
        ∀ q, PacketLabelGrowth (V'.state (S'.history q)).family
          (V'.state (S'.history q)).evaluation J (g J)) :
    (U.certified O S → U.TransportCertificate base c g (R.frameOverlay O) S') ∧
    (∀ R₀ : PacketRequest m n k b, R₀.Refines (R.frameOverlay O) → S'.GrowthAt R₀ g) ∧
    (S.StartFloor → S'.StartFloor) ∧
    (S.SlowStrips → S'.SlowStrips) ∧
    (UniformHorizontalPhase S.family → UniformHorizontalPhase S'.family) ∧
    ∀ (x : ℕ → Space n) (center : ℕ → ℝ),
      (S.ValueOffsetProfile x center → S'.ValueOffsetProfile x center) ∧
      (S.SlowValueOffsetProfile x center → S'.SlowValueOffsetProfile x center) := by
  have room (q : ℕ) (sign : Bool) (j : Fin m) :
      (S'.family.test q).geometry.room sign j = (S.family.test q).geometry.room sign j := by
    rw [hfamily]
    exact (S.family.test q).weaken_room_of_backstep
      (PacketRequest.frameOverlay_refines_right hRO) rfl sign j
  have start (q : ℕ) : (S'.family.test q).geometry.commonStart =
      (S.family.test q).geometry.commonStart := by
    rw [hfamily]
    exact (S.family.test q).geometry_backstep.symm
  constructor
  · intro hcert
    refine ⟨⟨O, S, himage, hcert⟩, ?_⟩
    intro L hL
    exact (hgrowth L hL.refines).1
  constructor
  · intro R₀ hR₀ L hL
    exact hgrowth L (hL.refines.trans hR₀)
  constructor
  · intro h
    unfold SelectedHistoryFamily.StartFloor at h ⊢
    simp only [start]
    rw [hfamily]
    exact h
  constructor
  · intro h
    unfold SelectedHistoryFamily.SlowStrips at h ⊢
    rw [hfamily]
    exact h
  constructor
  · intro h
    unfold UniformHorizontalPhase
    simp only [room]
    rw [hfamily]
    exact h
  · intro x center
    constructor
    · intro h
      unfold SelectedHistoryFamily.ValueOffsetProfile at h ⊢
      simp only [room, start]
      rw [hfamily]
      exact h
    · intro h
      unfold SelectedHistoryFamily.SlowValueOffsetProfile at h ⊢
      simp only [room, start]
      rw [hfamily]
      exact h

end Hilbert16.FramePolynomial
