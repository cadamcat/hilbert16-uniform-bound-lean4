import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The real interval preceding a trial
Source: `04-calculus.tex:40–77,223–241,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {ι : Type}
  {A : ControlledPacketTests F b₁ R ι} {near : Set (ComplexSpace n)} {order : ℕ}

/-- The strip and an earlier free ray give the product room on the interval
preceding the trial. Readiness is evaluated at both ends of that interval. -/
theorem FrameTrials.leadsBy_of_freeRay (X : FrameTrials C near order A)
    {far : RateThreshold m} {step : ℝ} {i : ι}
    (cut : (A.test i).workingAnchor - R.backstep < X.start i - step)
    (early : far.Ready (A.test i).path (X.start i - step))
    (start : far.Ready (A.test i).path (X.start i))
    (slow : X.tests.SlowAfter (fun a => X.start a - step))
    (ordinary : ∀ t, X.start i - step < t → X.tests.reference i t ∈ C.ordinaryDomain)
    (ray : FreeRay C (A.test i).path (X.start i - step)) : X.LeadsBy far step i := by
  refine ⟨cut, early, start, slow, fun t past => (C.real_domain_product _).mpr ⟨?_, ?_⟩⟩
  · simpa only [freePathInput, Fin.append_left] using ordinary t past
  · simpa only [freePathInput, Fin.append_right] using ray t past

#print axioms FrameTrials.leadsBy_of_freeRay

end Hilbert16.CleanRoom
