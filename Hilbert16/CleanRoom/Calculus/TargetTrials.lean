import Hilbert16.CleanRoom.Calculus.InterpolantSlowWith
import Hilbert16.CleanRoom.Calculus.RealRays
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.TrialBandReads
/-! # Trials through complex targets of small height

At the points of a family of free paths one gives real curves of ordinary inputs with bounded jets, and complex
targets within a fixed multiple of the Taylor error. If the real backgrounds of a chart along these curves have
the jets of the reference backgrounds, there are trials of the chart whose complex inputs are the given targets.
When the heights and the jets at all points are at most one vanishing modulus of the time, the trials start at the given
lower ends and are slow after every start.
Source: `04-calculus.tex:46–77,660–664,663–709,795–855,927–939`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Points of a family of free paths with real curves and complex targets there. -/
structure TargetData (D : PacketCore Tag F n b) (order : ℕ) (J : ℕ) (M E : ℝ) (N : Set (Space n)) {n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι) (κ : Type) where
  member : κ → ι
  sign : κ → Bool
  band : κ → Fin m
  point : κ → ℂ
  curve : κ → ℝ → Space n
  target : κ → ComplexSpace n
  lower : κ → ℝ
  usable : ∀ a, point a ∈ usablePacketBand (A.test (member a)) (sign a) (band a)
  upward : ∀ a, 0 < signedHeight (sign a) (point a)
  before : ∀ a, lower a < (point a).re
  after : ∀ a, (A.test (member a)).workingAnchor - R₁.backstep ≤ lower a
  ray : ∀ a, FreeRay D (A.test (member a)).path (lower a)
  smooth : ∀ a, ContDiffAt ℝ ∞ (curve a) (point a).re
  value : ∀ a, curve a (point a).re ∈ N
  jets : ∀ a e, 0 < e → e ≤ J + 2 → ∀ j, |iteratedDeriv e (fun t => curve a t j) (point a).re| ≤ M
  error : ∀ a j, ‖target a j - realTaylor (J + 2) (fun t => (curve a t j : ℂ)) (point a).re (point a).im‖ ≤
    E * |(point a).im| ^ (J + 3)
  background : ∀ a l e, e ≤ order →
    realJet e (fun t => (D.realBackgroundFunction (freePathInput (A.test (member a)).path (curve a) t) l : ℂ)) (point a).re =
      realJet e (fun t => ((A.test (member a)).path.referenceBackground t l : ℂ)) (point a).re

/-- The jets and the heights are small near the anchors. -/
def TargetData.Slow {D : PacketCore Tag F n b} {order J : ℕ} {M E : ℝ} {N : Set (Space n)} {n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {κ : Type}
    (T : TargetData D order J M E N A κ) : Prop :=
  ∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(T.point a).re - (A.test (T.member a)).path.anchor| ≤ L →
    |(T.point a).im| ≤ modulus.value (T.point a).re ∧
      ∀ e, 0 < e → e ≤ J + 2 → ∀ j, |iteratedDeriv e (fun t => T.curve a t j) (T.point a).re| ≤ modulus.value (T.point a).re

end Hilbert16.CleanRoom
