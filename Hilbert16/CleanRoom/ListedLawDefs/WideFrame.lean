import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Definitions of a chart whose frame is served over a whole far region

The definitions of `Hilbert16.CleanRoom.Calculus.WideFrame` which the law of a list reads: free rays, real
neighbourhoods, slow backgrounds, wide charts and served charts. They stand below the joint law
(`Hilbert16.CleanRoom.JointLaw`). The theorems about them stay in `Hilbert16.CleanRoom.Calculus.WideFrame`; the one
theorem here (`realBackground_at`) is read by the families of a served chart (`ServedChart.carrier`).
Source: `02-flags.tex:33–71,305–322`; `04-calculus.tex:46–77,95–127,223–241,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The real free inputs of a path stay in the free room of the chart after `lower`.
Source: `04-calculus.tex:36–57`. -/
def FreeRay (C : PacketCore Tag F n b) (P : FreePath F) (lower : ℝ) : Prop :=
  ∀ t : ℝ, lower < t → (fun j => (Complex.exp (P.freeLog t j)).re) ∈ C.freeDomain

/-- A neighbourhood of the ordinary point whose real points lie in the ordinary room of the chart. -/
structure RealNeighbourhood (C : PacketCore Tag F n b) (near : Set (ComplexSpace n)) : Prop where
  opened : IsOpen near
  contains : complexify b ∈ near
  real : ∀ x : Space n, complexify x ∈ near → x ∈ C.ordinaryDomain

/-- The real backgrounds of the chart have bounded real jets along the strip tests over the far tuned
paths of every controlled family, when the tests are slow after their starts. Source: `04-calculus.tex:46–57,663–694`. -/
def SlowBackgrounds (C : PacketCore Tag F n b) : Prop :=
  ∀ J : ℕ, ∃ (near : Set (ComplexSpace n)) (jets : ℕ), RealNeighbourhood C near ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
        (∀ i, TunedFreeRules (A.test i).path) →
        ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
          (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) → O.SlowAfter O.start →
          ∃ (M : ℝ) (H : RateThreshold m), 0 < M ∧ CommonFar A H ∧
            ∀ i (lower t : ℝ), lower < t → (A.test i).workingAnchor - R₁.backstep ≤ lower →
              O.start i ≤ lower → FreeRay C (A.test i).path lower → H.Ready (A.test i).path t →
              ∀ l a, a ≤ J → |iteratedDeriv a (fun s : ℝ => C.realBackgroundFunction
                (freePathInput (A.test i).path (O.reference i) s) l) t| ≤ M

/-- A packet with the frame of a chart over a far region of the free scales, which serves the frame and has
slow real backgrounds. Source: `04-calculus.tex:46–77,95–127,223–241,663–694`. -/
structure WideChart (C : PacketCore Tag F n b) where
  chart : PacketCore Tag F n b
  background : chart.background = C.background
  logarithm : chart.logarithm = C.logarithm
  lift : ∀ x ∈ C.realDomain, chart.realLift x = C.realLift x
  level : ℝ
  level_nonneg : 0 ≤ level
  region : farFree F level ⊆ chart.freeDomain
  slow : SlowBackgrounds chart
  served : ChartFrameServed chart

/-- A wide chart with the determinations, the order and the side power of its service.
Source: `04-calculus.tex:36–77,95–127,223–241,663–694`. -/
structure ServedChart (C : PacketCore Tag F n b) extends WideChart C where
  mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag
  order : ℕ
  power : ℝ
  room : 2 < power
  serves_at_power : ServesFramePowers chart mark order power
  first_mark : FirstMarks chart mark

/-- The service at the upper side power of a served chart. -/
theorem ServedChart.serves {C : PacketCore Tag F n b} (V : ServedChart C) :
    ServesFrame V.chart V.mark V.order V.power :=
  V.serves_at_power V.power V.room le_rfl

/-- Two scalars with one frame and one determination at a common real point have the same backgrounds there. -/
theorem realBackground_at {C D : PacketCore Tag F n b} (background : D.background = C.background) {x : Space (n + k)}
    (lift : D.realLift x = C.realLift x) (hC : x ∈ C.realDomain) (hD : x ∈ D.realDomain) :
    D.realBackgroundFunction x = C.realBackgroundFunction x := by
  have band : D.firstBand = C.firstBand := Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
  funext i
  obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (C.background true C.firstBand i) (C.realLift x)
      (fun j => (x j : ℂ)), s.value = (D.realBackground x hD i).value := by
    rw [← background, ← band, ← lift]
    exact ⟨D.realBackground x hD i, rfl⟩
  have same : s.value = (C.realBackground x hC i).value :=
    (C.background true C.firstBand i).overlap s.representative (C.realBackground x hC i).representative
      (s.same_lift.trans (C.realBackground x hC i).same_lift.symm) ⟨s.contains, (C.realBackground x hC i).contains⟩
  exact congrArg Complex.re ((D.realBackground_identity x hD i).symm.trans
    (hs.symm.trans (same.trans (C.realBackground_identity x hC i))))

end Hilbert16.CleanRoom
