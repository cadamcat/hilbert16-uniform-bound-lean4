import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Nonempty real targets in every finite ordinary request -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

private theorem eventually_tail_iff (P : ℕ → Prop) (N : ℕ) :
    (∀ᶠ q in atTop, P (q + N)) ↔ ∀ᶠ q in atTop, P q := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp h
    apply eventually_atTop.mpr
    refine ⟨Q + N, ?_⟩
    intro q hq
    have h := hQ (q - N) (by omega)
    simpa [Nat.sub_add_cancel (by omega : N ≤ q)] using h
  · intro h
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp h
    exact eventually_atTop.mpr ⟨Q, fun q hq => hQ (q + N) (by omega)⟩

private theorem tendsto_nat_tail (N : ℕ) : Tendsto (fun q : ℕ => q + N) atTop atTop :=
  tendsto_atTop.mpr fun Q => eventually_atTop.mpr ⟨Q, fun q hq => by omega⟩

/-- Removing a finite prefix retains all exact flag relations. -/
def FlagSequence.tail {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F) (N : ℕ) :
    FlagSequence F where
  scale q := A.scale (q + N)
  positive q i := A.positive (q + N) i
  diverges i := (A.diverges i).comp (tendsto_nat_tail N)
  hierarchy i j hij := (A.hierarchy i j hij).comp (tendsto_nat_tail N)
  background q := A.background (q + N)
  backgroundLimit := A.backgroundLimit
  background_converges := A.background_converges.comp (tendsto_nat_tail N)
  exact_dependency q i hi := A.exact_dependency (q + N) i hi

/-- Height blocks and saturation are unchanged by removal of a finite prefix. -/
theorem Saturated.tail {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    (hA : Saturated A) (N : ℕ) : Saturated (A.tail N) := by
  constructor
  · have hselected : SelectedHeightComparisons A := hA.1
    have hmono : StrictMono (fun q : ℕ => q + N) := fun _ _ h => Nat.add_lt_add_right h N
    exact hselected.reindex (fun q => q + N) hmono
  · intro i j hi hj hblock
    have hblock' : SameHeight A i j := by
      obtain ⟨⟨H, hH⟩, ⟨K, hK⟩⟩ := hblock
      exact ⟨⟨H, (eventually_tail_iff _ N).mp hH⟩,
        ⟨K, (eventually_tail_iff _ N).mp hK⟩⟩
    obtain ⟨hij, hlim⟩ := hA.2 i j hi hj hblock'
    exact ⟨hij, hlim.comp (tendsto_nat_tail N)⟩

/-- A genuine regime witness supplies actual targets in every ordinary room
containing the germ point. Empty test collections cannot certify this contract. -/
theorem PacketRegimeWitness.targets_nonempty {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (W : PacketRegimeWitness C) (R : PacketRequest m n k b) :
    Nonempty (PacketTargets C R) := by
  have hcomplex : Tendsto (fun q => fun j : Fin n =>
      (W.point q (Fin.castAdd k j) : ℂ)) atTop (𝓝 (fun j => (b j : ℂ))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp W.ordinary_converges) j)
  have hroom := hcomplex.eventually
    (R.ordinary.smaller_open.mem_nhds R.ordinary.contains_germ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hroom
  refine ⟨{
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
    flag := W.flag.tail N
    flag_saturated := W.flag_saturated.tail N
    flag_scale := fun q i => W.flag_scale (q + N) i
    flag_background := fun q i => W.flag_background (q + N) i
  }⟩

#print axioms PacketRegimeWitness.targets_nonempty

end Hilbert16.Blueprint
