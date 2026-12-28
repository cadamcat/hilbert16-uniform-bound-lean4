import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.Separation.SuccessorFamilies
/-! # Certified point samples of an anchor-window family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The selected certified samples for the forward columns of one working
family. The certified output still has its own common strips and anchors.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112,1211–1299,1335–1392`;
`04-calculus.tex:34–77,80–90,528–534,660–664,690–817`. -/
def CertifiedWindowPointsAt (D : PacketData C) (R₀ : PacketRequest m n k b) (side width : ℝ)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (lift : ι → Bool → Fin m → Tag) : Prop :=
  ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
  ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
    (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
    (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max Lc 0) ≤ (z q).re) →
    (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
    ∃ (ψ : ℕ → ℕ) (S : Hilbert16.Separation.ControlledHistoryFamily D R₀), StrictMono ψ ∧
      D.uniform_forward_anchors.certified R₀ S ∧ S.GrowthAt R₀ D.uniform_forward_anchors.growthBound ∧
      S.SlowStrips ∧ WithinControls S.family K H side ∧
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
      (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
      ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q) sign j
        (z (ψ q))

/-- The certified point supply from controlled families whose ordinary jet
moduli are given on the original anchor windows. -/
def CertifiedWindowThrough (D : PacketData C) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ L₀ : PacketRequest m n k b, L₀.retainedJoins = ∅ →
  ∃ (R₀ : PacketRequest m n k b) (N : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (width : ℝ),
    IsOpen N ∧ complexify b ∈ N ∧ (∀ j, 0 < θ j) ∧ L₀.Refines R₀ ∧ R₀.retainedJoins = ∅ ∧
    ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
      (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ N →
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag) (controls : FamilyControls m),
        A.WithinWindowControls controls → D.carrier.Carries A → (∀ i, lift i = mark (A.test i).path.freeLog) →
        CertifiedWindowPointsAt D R₀ side width A lift

/-- A certified window supply can also read a family with whole-forward
control. -/
theorem CertifiedWindowThrough.through {D : PacketData C} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (supply : CertifiedWindowThrough D mark) : CertifiedThrough D mark := by
  intro L₀ noJoins
  obtain ⟨R₀, N, jets, side, θ, width, opened, centre, θ0, refines, joinless, points⟩ := supply L₀ noJoins
  refine ⟨R₀, N, jets, side, θ, width, opened, centre, θ0, refines, joinless, ?_⟩
  intro W jet taylor weight angles room ι A lift controls within carried marks
  exact points W jet taylor weight angles room ι A lift controls
    ⟨within.hard, within.explicit, within.floor, within.buffers, within.jets⟩ carried marks

#print axioms CertifiedWindowThrough.through

end Hilbert16.CleanRoom
