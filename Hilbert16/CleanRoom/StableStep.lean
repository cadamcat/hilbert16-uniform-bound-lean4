import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableSlice
/-! # The correction of a single structural step

The real graph selects an increasing sequence and preserves every
free input of the sampled anchors. The displaced root is therefore
enough to control all the earlier positions on that same sequence.
Source: `05-elimination.tex:319–332,383–400,425–435,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I W E : Endpoint source}
  {free : Fin r → Fin I.k} {ρ : ℕ → ℝ} {pw : ℕ}

theorem one_step_length {i : Instruction} (step : E.instructions = W.instructions ++ [i]) :
    E.path.length = W.path.length + 1 := by
  simpa only [instructions, List.length_map, List.length_append, List.length_singleton]
    using congrArg List.length step

theorem StableThrough.extend_step (prior : I.StableThrough W free ρ pw) (tail : W.Earlier E)
    (hk : I.k = W.k) {i : Instruction} (step : E.instructions = W.instructions ++ [i])
    (plain : i ≠ .adjust) (s : ℕ → ℕ) (clock : W.indexAt E tail = s)
    (move : tail.Small (ρ ∘ s) pw)
    (room : RoomIn W.anchors.point ρ pw (frozenSlice (fun j => Fin.cast hk (free j)) W.anchors.point)
      W.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    I.StableThrough E free (ρ ∘ s) pw := by
  subst s
  refine prior.trans tail hk (StableThrough.single (Earlier.Stable.of_plain move ?_)
    (one_step_length step).le ?_) room unit
  · rw [step, List.drop_left]
    exact fun j hj => (List.mem_singleton.mp hj).symm ▸ plain
  · exact (indexAt_strictMono tail).tendsto_atTop.eventually (unit.mono fun _ h => h.1)

#print axioms one_step_length
#print axioms StableThrough.extend_step

end Hilbert16.CleanRoom.Endpoint
