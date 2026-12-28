import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Target sequences from a regime witness
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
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

private def tailFlag {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (N : ℕ) : FlagSequence F where
  scale q := A.scale (q + N)
  positive q i := A.positive (q + N) i
  diverges i := (A.diverges i).comp (tendsto_nat_tail N)
  hierarchy i j hij := (A.hierarchy i j hij).comp (tendsto_nat_tail N)
  background q := A.background (q + N)
  backgroundLimit := A.backgroundLimit
  background_converges := A.background_converges.comp (tendsto_nat_tail N)
  exact_dependency q i hi := A.exact_dependency (q + N) i hi

private theorem saturated_tail {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    (hA : Saturated A) (N : ℕ) : Saturated (tailFlag A N) := by
  constructor
  · intro i j hij
    rcases hA.1 i j hij with hsame | hsep
    · rcases hsame with ⟨⟨M, hM⟩, ⟨K, hK⟩⟩
      apply Or.inl
      exact ⟨⟨M, (eventually_tail_iff _ N).mpr hM⟩,
        ⟨K, (eventually_tail_iff _ N).mpr hK⟩⟩
    · exact Or.inr fun K => (eventually_tail_iff _ N).mpr (hsep K)
  · intro i j hi hj hsame
    have hsame' : SameHeight A i j := by
      rcases hsame with ⟨⟨M, hM⟩, ⟨K, hK⟩⟩
      exact ⟨⟨M, (eventually_tail_iff _ N).mp hM⟩,
        ⟨K, (eventually_tail_iff _ N).mp hK⟩⟩
    obtain ⟨hij, hratio⟩ := hA.2 i j hi hj hsame'
    refine ⟨hij, ?_⟩
    exact hratio.comp (tendsto_nat_tail N)

/- Proof sketch. `W.ordinary_converges` and `R.ordinary.smaller_open`, `R.ordinary.contains_germ` (complexification is continuous) give `N` with `(fun j => (W.point q (Fin.castAdd k j) : ℂ)) ∈ R.ordinary.smaller` for `q ≥ N`. Targets on the tail `q ↦ W.point (q + N)`: `firstBand := C.firstBand`, `lift q := C.realLift (point q)`, `central`, `logarithm`, `background` from `C.realCentral`, `C.realLogarithm`, `C.realBackground`; real values from `C.real_logarithm_values`, `C.real_background_values`; flag the shifted `W.flag` (shift `scale`, `background`; `positive`, `diverges` and `hierarchy` compose with `tendsto_add_atTop_nat`; `exact_dependency` pointwise) and saturation of the shifted flag (`SameHeight`/`HeightSeparated` are eventual statements, `Filter.tendsto_add_atTop_iff_nat`); `flag_scale`, `flag_background` from `W.flag_scale`, `W.flag_background`. -/
/-- A regime witness supplies target sequences for every finite request: a tail of its anchors lies in the request's smaller ordinary room. -/
theorem nonempty_packetTargets {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (W : PacketRegimeWitness C) (R : PacketRequest m n k b) :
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
    flag := tailFlag W.flag N
    flag_saturated := saturated_tail W.flag_saturated N
    flag_scale := fun q i => W.flag_scale (q + N) i
    flag_background := fun q i => W.flag_background (q + N) i
  }⟩

end Hilbert16.OneRateLayers
