import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Certified point samples with bounded ordinary strip slopes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- A served strip carries its fixed domain and slope bound to the tests
used to read the requested points. -/
theorem WindowFrameServing.boundedTestStrips {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {power : ℝ} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {W : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ W ι}
    {X : WindowFrameTrials C near order A} (S : WindowFrameServing C mark power R X) :
    BoundedTestStrips S.actual.test := by
  refine ⟨X.tests.width, X.tests.bound, X.tests.width_positive, X.tests.bound_positive.le, fun i z _ thin => ?_⟩
  rw [S.ordinary i, X.tests.test_domain, X.tests.test_value]
  exact ⟨thin, X.tests.slope_bound i z thin⟩

#print axioms WindowFrameServing.boundedTestStrips

end Hilbert16.CleanRoom
