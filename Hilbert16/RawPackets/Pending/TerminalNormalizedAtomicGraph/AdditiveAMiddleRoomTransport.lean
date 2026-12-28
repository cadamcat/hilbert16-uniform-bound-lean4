import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The same additive chamber after eventual argument identification -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalRecords
open scoped Topology

/-- An additive middle call has only limiting clock conditions. Its
ordinary ball and independent affine chamber therefore survive eventual
argument equality, with their original positive margins.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
def additiveAMiddleRoomOfEventuallyEq {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    (z z' : ℕ → Space Q.call.argumentCount) (heq : z =ᶠ[atTop] z')
    (room : LargeTerminalCallRoom Q.call z) : LargeTerminalCallRoom Q.call z' where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive := room.radius_positive
  ordinary_converges := room.ordinary_converges.congr' (heq.mono fun _ h => congrArg Q.primitive.model.withoutClocks h)
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := by
    intro i
    obtain ⟨ε, hε, hmargin⟩ := room.margin i
    refine ⟨ε, hε, ?_⟩
    filter_upwards [heq, hmargin] with n hn hm
    change room.lower i + ε ≤ ∑ j, room.coefficient i j * Q.primitive.model.clock j (z' n)
    change room.lower i + ε ≤ ∑ j, room.coefficient i j * Q.primitive.model.clock j (z n) at hm
    rwa [← hn]
  regime := by
    change Tendsto (fun n => Q.primitive.model.clock 1 (z' n) / Q.primitive.model.clock 0 (z' n)) atTop atTop ∧
      (Tendsto (fun n => Q.primitive.model.clock 0 (z' n)) atTop atTop ∨
        ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => Q.primitive.model.clock 0 (z' n)) atTop (𝓝 q))
    have hreg : Tendsto (fun n => Q.primitive.model.clock 1 (z n) / Q.primitive.model.clock 0 (z n)) atTop atTop ∧
      (Tendsto (fun n => Q.primitive.model.clock 0 (z n)) atTop atTop ∨
        ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => Q.primitive.model.clock 0 (z n)) atTop (𝓝 q)) := room.regime
    refine ⟨hreg.1.congr' (heq.mono fun _ h => congrArg (fun x =>
      Q.primitive.model.clock 1 x / Q.primitive.model.clock 0 x) h), ?_⟩
    rcases hreg.2 with hinf | ⟨q, hq, hlim⟩
    · exact Or.inl (hinf.congr' (heq.mono fun _ h => congrArg (Q.primitive.model.clock 0) h))
    · exact Or.inr ⟨q, hq, hlim.congr' (heq.mono fun _ h => congrArg (Q.primitive.model.clock 0) h)⟩

end Hilbert16.RawPackets
