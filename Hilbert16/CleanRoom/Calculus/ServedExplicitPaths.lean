import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Explicit paths of the served families

A served member runs on the free logarithms, the anchor and the free marks of its reference member, and its path starts no
later. When the reference member is explicit from a column at most the served working start, the served member is
explicit from its own working start. A trial which starts past the cut of its member gives that column.
Source: `02-flags.tex:288–336,389–392,429–487`; `04-calculus.tex:46–77,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
  {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
  {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials C near order A}

/-- A served member is explicit from its working start when its reference member is explicit down to a cut at most that
start, after the start of the reference, and the served path starts no later.
Source: `02-flags.tex:288–336,429–487`; `04-calculus.tex:795–855`. -/
theorem FrameServing.explicit (S : FrameServing C mark power W X) {i : ι} {cut : ℝ}
    (explicit : ExplicitPath (A.test i).path cut) (start : (S.actual.test i).path.start ≤ (A.test i).path.start)
    (started : (A.test i).path.start ≤ cut) (later : cut ≤ (S.actual.test i).workingAnchor - W.backstep) :
    ExplicitPath (S.actual.test i).path ((S.actual.test i).workingAnchor - W.backstep) :=
  (explicit.of_same (S.free_log i) (S.anchor i) ((S.marks i).trans explicit.free_marks) start started).mono later

/-- A served member which starts at its trial is explicit from its working start when its reference member is explicit
from its own working start and the trial starts past the cut of the member.
Source: `02-flags.tex:288–336,429–487`; `04-calculus.tex:46–77,795–855`. -/
theorem FrameServing.explicit_of_start (S : FrameServing C mark power W X) {i : ι}
    (explicit : ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep))
    (start : (S.actual.test i).path.start ≤ (A.test i).path.start)
    (cut : (A.test i).workingAnchor - R₁.backstep < X.start i)
    (served : (S.actual.test i).geometry.commonStart = X.start i) :
    ExplicitPath (S.actual.test i).path ((S.actual.test i).workingAnchor - W.backstep) :=
  S.explicit explicit start (A.test i).path_backstep (by rw [← (S.actual.test i).geometry_backstep, served]; exact cut.le)

#print axioms FrameServing.explicit
#print axioms FrameServing.explicit_of_start

end Hilbert16.CleanRoom
