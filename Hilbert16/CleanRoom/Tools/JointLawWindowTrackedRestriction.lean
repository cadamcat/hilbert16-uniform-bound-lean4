import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.RequestRooms.AngularRooms
/-! # Restricting one bounded tracked family to its selected samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {R : PacketRequest m n k b} {ι κ : Type}

/-- The selected samples use the tests, evaluation and common controls
of the single bounded reply on the ready trials. -/
theorem WindowTrackedFamily.reindex {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (T : WindowTrackedFamily V near growth A E) (index : κ → ι) :
    WindowTrackedFamily V near growth (A.reindex index) (fun i => E (index i)) := by
  obtain ⟨O, box, whole, references, compact, inside, range, ordinary, started, slow⟩ := T.strips
  obtain ⟨angles, side, inAngles⟩ := T.angular
  obtain ⟨p, low, high, power⟩ := T.power
  refine ⟨⟨O.reindex index, box, fun i => whole (index i), fun i => references (index i), compact, inside,
    fun i => range (index i), fun i => ordinary (index i), fun i => started (index i), slow.reindex index⟩,
    fun i => T.explicit (index i), ⟨angles, side, fun i => inAngles (index i)⟩, ?_, fun i => T.lifts (index i),
    ⟨p, low, high, fun i => power (index i)⟩, fun L fit => ?_⟩
  · exact T.taylor.map fun H => ⟨H.constant, H.constant_positive, H.smallJets,
      fun i => H.real_jet_bound (index i), fun L i => H.positive_jet_small L (index i), fun i => H.comparison (index i)⟩
  · exact framePolyLabelGrowth_reindex A E index L _ (T.labels L fit)

#print axioms WindowTrackedFamily.reindex

end Hilbert16.CleanRoom.JointGrowth
