import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Tools.JointLawComplexTargetStrips
/-! # Common column moduli on the original path-anchor windows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι κ : Type}

/-- The original family's Taylor modulus and angular height modulus pay
the two-point interpolation data on its anchor windows. The modulus
depends on the input family and the window, with no numerical choice
from the selected targets afterward.
Source: `04-calculus.tex:46–57,695–712`. -/
theorem ordinaryColumnModulus_aboutPathAnchors (A : ControlledPacketTests F b R ι)
    {M : ℕ} (T : OrdinaryTaylorControl A M) (member : κ → ι) (point second : κ → ℂ)
    (sign sign' : κ → Bool) (band band' : κ → Fin m)
    (atPoint : ∀ a, point a ∈ ((A.test (member a)).geometry.room (sign a) (band a)).domain)
    (atSecond : ∀ a, second a ∈ ((A.test (member a)).geometry.room (sign' a) (band' a)).domain)
    (column : ∀ a, (second a).re = (point a).re) :
    ∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a,
      |(point a).re - (A.test (member a)).path.anchor| ≤ L →
      |(point a).im| ≤ modulus.value (point a).re ∧
        |(second a).im| ≤ modulus.value (point a).re ∧
        ∀ j e, 0 < e → e ≤ M →
          ‖realJet e (fun v => ((A.test (member a)).ordinary.real_reference v j : ℂ)) (point a).re‖ ≤
            modulus.value (point a).re := by
  intro L
  let μ := addModulus A.angularHeightModulus (T.smallJets L)
  refine ⟨μ, fun a close => ?_⟩
  have heightLe : A.angularHeightModulus.value (point a).re ≤ μ.value (point a).re :=
    le_add_of_nonneg_right ((T.smallJets L).nonnegative (point a).re)
  have first := A.angular_height_bound (member a) (sign a) (band a) (atPoint a)
  have next := A.angular_height_bound (member a) (sign' a) (band' a) (atSecond a)
  rw [column a] at next
  obtain ⟨started, past⟩ := room_point_columns A (member a) (atPoint a)
  have domain := real_mem_ordinaryDomain A (member a) started
  refine ⟨first.trans heightLe, next.trans heightLe, fun j e positive high => ?_⟩
  exact (T.positive_jet_small L (member a) j e positive high _ domain past close).trans
    (le_add_of_nonneg_left (A.angularHeightModulus.nonnegative (point a).re))

#print axioms ordinaryColumnModulus_aboutPathAnchors

end Hilbert16.CleanRoom.JointGrowth
