import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Base
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Seeds of the chart-frame library at the context's states -/

noncomputable section

namespace Hilbert16.Blueprint

/- Proof sketch. Fix a history `h`; write `T` for the state's test `(state h).family.test ()`.
- Base packet `some x`: the recipe `SeedRecipe.base` has the single source `some x`; take
  `Es _ := Ev` with `Ev` from `hseed h x`. Its seed condition (`chartFrameSource … |>.Good`) is
  `ChartFrameBackgroundEvaluation E Q₀.regular Ev` (from `hseed`) and `ChartTestRooms E T`
  (`(hstates h).2.1`); its lifts are the state's (`hseed`, `congrFun` twice).
- Base packet `none` and the context recipe (`SeedRecipe.context … none`): the single source is `none`,
  whose core is `Q₀.core` by `rfl`; take `Es _ := (state h).evaluation ()`, seed condition
  `(hstates h).1` and `(hstates h).2.1`, lifts by `rfl`.
At most about 40 proof lines (`Option.rec` on the base packet; `Fin 1` sources). -/
/-- **Seeds of the chart-frame library**: at every availability state of the context, every base
packet of the library (the context `none` and the packets `Y x`) and the context's recipe have
source evaluations on the state's test with the state's lifts, satisfying the chart seed condition
(chart-frame background evaluations on a test with the chart rooms), at any preparation.
Source: 03-separation.tex:78–112; 04-calculus.tex:90–127. -/
theorem chartFrameLibrary_seeds {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)} (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} (Y : β → FrameAtom Q₀.core)
    (hseed : ∀ h : Q₀.data.availability.History, ∀ x : β,
      ∃ Ev : PacketEvaluation (Y x).core
          ((Q₀.data.availability.state h).family.test ()),
        Ev.lift = ((Q₀.data.availability.state h).evaluation ()).lift ∧
          ChartFrameBackgroundEvaluation E Q₀.regular Ev)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)) :
    (∀ o : Option β, FrameStateSeeds Q₀.data
        (fun o : Option β => chartFrameSource E Q₀.regular
          (Option.elim o (FrameAtom.context Q₀.core) Y)) prepare refines
        (SeedRecipe.base (fun o : Option β => chartFrameSource E Q₀.regular
          (Option.elim o (FrameAtom.context Q₀.core) Y)) prepare refines o)) ∧
      FrameStateSeeds Q₀.data
        (fun o : Option β => chartFrameSource E Q₀.regular
          (Option.elim o (FrameAtom.context Q₀.core) Y)) prepare refines
        (SeedRecipe.context (fun o : Option β => chartFrameSource E Q₀.regular
          (Option.elim o (FrameAtom.context Q₀.core) Y)) prepare refines none) := by
  constructor
  · intro o h
    obtain ⟨hbg, hrooms, -⟩ := hstates h
    cases o with
    | none =>
      refine ⟨fun _ => (Q₀.data.availability.state h).evaluation (), ?_, ?_⟩
      · intro _
        exact ⟨hbg, hrooms⟩
      · intro _ _ _
        rfl
    | some x =>
      obtain ⟨Ev, hlift, hEvbg⟩ := hseed h x
      refine ⟨fun _ => Ev, ?_, ?_⟩
      · intro _
        exact ⟨hEvbg, hrooms⟩
      · intro _ sign j
        exact congrFun (congrFun hlift sign) j
  · intro h
    obtain ⟨hbg, hrooms, -⟩ := hstates h
    refine ⟨fun _ => (Q₀.data.availability.state h).evaluation (), ?_, ?_⟩
    · intro _
      exact ⟨hbg, hrooms⟩
    · intro _ _ _
      rfl

end Hilbert16.Blueprint
