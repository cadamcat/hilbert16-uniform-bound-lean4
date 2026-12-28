import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `PacketRegimeWitness.exists_tail_targets`

One declaration of `Hilbert16.Blueprint.Elimination.Normalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every finite request contains a literal tail of any specified regime
witness `W : PacketRegimeWitness C`. Source: `03-separation.tex:78–112`. -/
theorem PacketRegimeWitness.exists_tail_targets {C : PacketCore Tag F n b}
    (W : PacketRegimeWitness C) (O : PacketRequest m n k b) :
    ∃ N : ℕ, ∃ T : PacketTargets C O, ∀ q, T.point q = W.point (q + N) := by
  have hcomplex : Tendsto (fun q => fun j : Fin n =>
      (W.point q (Fin.castAdd k j) : ℂ)) atTop (𝓝 (fun j => (b j : ℂ))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp W.ordinary_converges) j)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcomplex.eventually
    (O.ordinary.smaller_open.mem_nhds O.ordinary.contains_germ))
  have hmono : StrictMono (fun q : ℕ => q + N) := fun _ _ h => Nat.add_lt_add_right h N
  refine ⟨N, {
    firstBand := C.firstBand
    firstBand_zero := C.firstBand_zero
    point := fun q => W.point (q + N)
    point_admissible := fun q => W.admissible (q + N)
    lift := fun q => C.realLift (W.point (q + N))
    lift_real := fun _ => rfl
    central := fun q => C.realCentral _ (W.admissible (q + N))
    logarithm := fun q i => C.realLogarithm _ (W.admissible (q + N)) i
    background := fun q i => C.realBackground _ (W.admissible (q + N)) i
    logarithm_real := fun q i => C.real_logarithm_values _ (W.admissible (q + N)) i
    background_real := fun q i => C.real_background_values _ (W.admissible (q + N)) i
    ordinary_range := fun q => hN (q + N) (by omega)
    flag := W.flag.reindex (fun q => q + N) hmono
    flag_saturated := Saturated.reindex W.flag_saturated (fun q => q + N) hmono
    flag_scale := fun q i => W.flag_scale (q + N) i
    flag_background := fun q i => W.flag_background (q + N) i
  }, fun _ => rfl⟩
