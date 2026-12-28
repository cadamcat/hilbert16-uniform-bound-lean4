import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Plain trial reads for analytic operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The zero-weight part of joint window service. The bounds at each trial
point are read at that point's own mark.
Source: `04-calculus.tex:197–205,540–605,795–855`. -/
def PlainWindowBandReadsIn (D : PacketCore Tag F n b)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (K : Fin s → PacketCore Tag F n b) (R : PacketRequest m n k b) (side back : ℝ)
    (join : Fin m → ℝ) (jets : ℕ) (room : Set (ComplexSpace n)) (lead : ℝ) : Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {Q : PacketRequest m n₁ k b₁} {κ : Type} (ref : ControlledPacketTests F b₁ Q κ),
    side ≤ Q.minimumSideWeight → (∀ j, Q.maximumJoinEpsilon j ≤ join j) →
    jets ≤ Q.jetOrder → jets ≤ Q.taylorOrder → Q.backstep < R.backstep → ref.InAngularRooms →
    (∀ a, TunedFreeRules (ref.test a).path) →
    (∀ a, ExplicitPath (ref.test a).path ((ref.test a).workingAnchor - Q.backstep)) →
    ∀ inner : ℝ, inner < power → (∀ a, (ref.test a).geometry.sidePower ≤ inner) →
      ∀ {near : Set (ComplexSpace n)} (X : WindowFrameTrials D near order ref), X.box ⊆ room →
        ∃ (start : RateThreshold m) (M : ℝ), CommonFar ref start ∧ 0 < M ∧
          ∀ ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar ref far ∧
            ∀ a, far.Ready (ref.test a).path (X.point a).re →
              ∀ step : ℝ, back ≤ step → X.LeadsBy start step a → X.start a + lead < (X.point a).re →
                ∀ e, ∃ rep : RepresentativeAt ((K e).raw (X.sign a) ⟨(X.band a).castSucc, 0⟩)
                    (mark (ref.test a).path.freeLog (X.sign a) (X.band a)) (X.input a),
                  BandRead (K e) R M 0 ε (fun l => (ref.test a).path.referenceLog (F.freeNode l) (X.point a).re) rep

end Hilbert16.CleanRoom.PositiveAnalytic
