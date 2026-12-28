import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Transport
/-! # Flag determinations after a change of ordinary inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

/-- Pull the selected determination back on an actual admitted old
sample. The new cutoff and jet domains are not extrapolated beyond
represented points. Source: `04-calculus.tex:95–109,1107–1137`. -/
theorem Stage.localPullback.sample
    {π : ComplexSpace (l + k) → ComplexSpace (n + k)}
    {old : LiftedFunction Tag (n + k)} {new : LiftedFunction Tag (l + k)}
    (p : Stage.localPullback π old new)
    {t : Tag} {input : ℂ → ComplexSpace (l + k)} {z : ℂ}
    (cont : ContinuousAt input z) (u : RepresentativeAt old t (π (input z))) :
    z ∈ Seed.domain new input t ∧ (Seed.along new input t).jet [] z = u.value := by
  obtain ⟨v,hv⟩ := p.2 t _ u
  exact ⟨Seed.mem_domain cont v,
    (Seed.along_jet new input t cont v []).trans hv.self_of_nhds⟩

namespace Move

variable (M : Move b c) (Y : Fin (d + 1) → RealPacketField Tag F n b)
  (ok : (M.calculate Y).isSome) (i : Fin (d + 1))

theorem log_pullback (ok : (M.calculate Y).isSome) (i : Fin (d + 1))
    (sign : Bool) (j r : Fin m) :
    Stage.localPullback (M.complexInput k) ((Y i).core.logarithm sign j r)
      ((M.slots Y ok i).core.logarithm sign j r) :=
  (((M.calculate Y).get ok).property.2 i).2.2.2.2.2.2.1 sign j r

theorem background_pullback (ok : (M.calculate Y).isSome) (i : Fin (d + 1))
    (sign : Bool) (j r : Fin m) :
    Stage.localPullback (M.complexInput k) ((Y i).core.background sign j r)
      ((M.slots Y ok i).core.background sign j r) := by
  rw [(Y i).core.background_raw_identity, (M.slots Y ok i).core.background_raw_identity]
  exact (((M.calculate Y).get ok).property.2 i).2.2.2.2.2.2.2.2.1 r sign _

#print axioms Stage.localPullback.sample
#print axioms log_pullback
#print axioms background_pullback

end Move
end Hilbert16.CleanRoom
