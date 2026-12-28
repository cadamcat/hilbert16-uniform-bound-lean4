import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
/-! # Cofinal packet restrictions retain the actual flag reference -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter Elimination
open scoped Topology

/-- A real target request can be reached on an actual tail of the SAME
regime points, rather than on an unrelated existential target sequence. -/
theorem PacketRegimeWitness.targets_tail {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (W : PacketRegimeWitness C)
    (R : PacketRequest m n k b) :
    ∃ N : ℕ, ∃ T : PacketTargets C R, ∀ q, T.point q = W.point (q + N) := by
  have hcomplex : Tendsto (fun q => fun j : Fin n =>
      (W.point q (Fin.castAdd k j) : ℂ)) atTop (𝓝 (fun j => (b j : ℂ))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp W.ordinary_converges) j)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcomplex.eventually
    (R.ordinary.smaller_open.mem_nhds R.ordinary.contains_germ))
  let T : PacketTargets C R := {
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
    flag_background := fun q i => W.flag_background (q + N) i }
  exact ⟨N, T, fun _ => rfl⟩

/-- Eventual reference coverage supplies an actual regime on a tail of
those SAME coordinates, with their original scale and background data.
Source: 11-counting.tex:864–879. -/
theorem FieldFlagIdentity.reference_regime {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {P : RealPacketField Tag F n b} {C : RealFlagCoordinates F n b}
    (H : FieldFlagIdentity P C) :
    ∃ N : ℕ, ∃ W : PacketRegimeWitness P.core, ∀ q, W.point q = C.reference (q + N) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp H.covered
  have admissible : ∀ q, C.reference (q + N) ∈ P.core.realDomain :=
    fun q => hN (q + N) (by omega)
  let W : PacketRegimeWitness P.core := {
    point := fun q => C.reference (q + N)
    admissible := admissible
    ordinary_converges := by
      simpa only [Function.comp_def] using C.ordinary_limit.comp (tendsto_add_atTop_nat N)
    flag := C.flag.tail N
    flag_saturated := C.flag_saturated.tail N
    flag_scale := by
      intro q i
      change C.flag.scale (q + N) i = _
      rw [C.reference_scale]
      have h := congrFun (H.scales _ (admissible q)) i
      simpa only [RealPacketField.scale, dif_pos (admissible q)] using h.symm
    flag_background := by
      intro q i
      change C.flag.background (q + N) i = _
      rw [C.reference_background]
      exact (congrArg Complex.re (H.backgrounds _ (admissible q) i)).symm }
  exact ⟨N, W, fun _ => rfl⟩

/-- Cofinality against all actual real targets retains the original flag
reference after one finite tail. A new coverage premise is unnecessary.
Source: 04-calculus.tex:245–354; 11-counting.tex:864–879. -/
theorem PacketRestriction.reference_covered {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {P : RealPacketField Tag F n b} {C : RealFlagCoordinates F n b}
    {D : PacketCore Tag F n b} (H : FieldFlagIdentity P C)
    (restriction : PacketRestriction P.core D) (R : PacketRequest m n k b) :
    ∀ᶠ q in atTop, C.reference q ∈ D.realDomain := by
  obtain ⟨N, W, hW⟩ := H.reference_regime
  obtain ⟨R', _, hcofinal⟩ := restriction.cofinal R
  obtain ⟨M, T, hT⟩ := W.targets_tail R'
  have htail : ∀ᶠ q in atTop, C.reference ((q + M) + N) ∈ D.realDomain := by
    filter_upwards [hcofinal T] with q hq
    simpa only [hT q, hW (q + M)] using hq
  obtain ⟨K, hK⟩ := eventually_atTop.mp htail
  apply eventually_atTop.mpr
  refine ⟨K + M + N, ?_⟩
  intro q hq
  have h := hK (q - (M + N)) (by omega)
  have heq : (q - (M + N) + M) + N = q := by omega
  rwa [heq] at h

#print axioms PacketRegimeWitness.targets_tail
#print axioms FieldFlagIdentity.reference_regime
#print axioms PacketRestriction.reference_covered

end Hilbert16.Blueprint
