import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PreparedWindowTracking
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
/-! # The bounded point certificate in the prepared scalar room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Set
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near U : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : OwnAnswers V growth}

/-- The native point samples through one scalar answer are also tracked
in any neighbourhood containing their prepared strip box. -/
theorem WindowTrackedLiftThrough.mono {a : P.answers.Answer}
    (lift : WindowTrackedLiftThrough P U a) (within : U ⊆ near) : WindowTrackedLiftThrough P near a := by
  obtain ⟨jets, side, θ, Dfix, θ0, serve⟩ := lift
  refine ⟨jets, side, θ, Dfix, θ0, fun W jet taylor weight angles boxes ι A seed K controls carried marked => ?_⟩
  obtain ⟨K', H, sample⟩ := serve W jet taylor weight angles boxes ι A seed K controls carried marked
  refine ⟨K', H, fun Lc sign band i z inRoom geZero below lead far => ?_⟩
  obtain ⟨ψ, B, E, bounds, uniform, strict, tracked, read⟩ := sample Lc sign band i z inRoom geZero below lead far
  exact ⟨ψ, B, E, bounds, uniform, strict, tracked.mono within, read⟩

/-- At each joinless seed, use the same local box as the prepared
terminal reads of the bounded point family. -/
theorem OwnAnswers.certifiedBoundedThrough_of_localLifts {service : RoomService V near} {regime : PacketRegimeWitness C}
    (within : P.FirstRoomsIn service) (later : (P.windowTrackedHistories service regime within).LaterFamilies)
    (targets : (P.windowTrackedHistories service regime within).TargetFamilies)
    (probes : (P.windowTrackedHistories service regime within).ProbesAndAims) (order : ℕ)
    (coherence : PacketCoherence C order P.plan)
    (lifts : ∀ R, WindowTrackedLiftThrough P (P.answers.working (P.first R)).ordinary.larger (P.first R)) :
    CertifiedBoundedThrough ((P.windowTrackedHistories service regime within).datum regime later targets probes order coherence)
      V.mark :=
  certifiedBoundedThrough_windowHistories P service regime within regime later targets probes order coherence
    (fun R => WindowTrackedLiftThrough.mono (lifts R) (within.1 R))

#print axioms WindowTrackedLiftThrough.mono
#print axioms OwnAnswers.certifiedBoundedThrough_of_localLifts

end Hilbert16.CleanRoom.JointGrowth
