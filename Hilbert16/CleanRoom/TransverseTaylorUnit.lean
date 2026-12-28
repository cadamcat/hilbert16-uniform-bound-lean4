import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FlagWidth
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitPureWidth
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RelativeTaylorLimit
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.WidthScale
/-! # The rescaled Taylor difference after solving the transverse equation

Read the unit and the exact solved coordinate at the same input.
The resulting bound holds through every further change of the
history and uses just the original power comparison of the divisor.
Source: `05-elimination.tex:120–131,156–173,264–281,295–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E Z : Endpoint source}
  {γ : Space I.m} {v : StageWidth I} {power depth : ℕ}
  {u : ℕ → ℝ} {a : ℝ} {slot : Fin (I.n + I.k)}

theorem transverse_size (h : I.Earlier Z) (calculus : Packages.FormulaPacketClosure source)
    (reg : v.Regular I) (hp : 0 < power) (limit : Tendsto u atTop (𝓝 a))
    (equation : ∀ᶠ i in atTop, I.inputAt Z h (Z.anchors.point i) slot =
      v.current I (I.inputAt Z h (Z.anchors.point i)) ^ power * u i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop,
      let x := I.inputAt Z h (Z.anchors.point i)
      |x slot| ≤ D * monomialValue I.field (halfExponent v.exponent) x ^ 2 := by
  obtain ⟨c, _, unit⟩ := h.unit_limit calculus reg
  have decay := h.strict_decay v.strict
  refine ⟨(|c| + 1) ^ power * (|a| + 1), by positivity, ?_⟩
  filter_upwards [equation, unit.abs.eventually (gt_mem_nhds (lt_add_one |c|)),
    limit.abs.eventually (gt_mem_nhds (lt_add_one |a|)), decay.eventually (ge_mem_nhds one_pos)]
    with i hi hu ha hm
  let x := I.inputAt Z h (Z.anchors.point i)
  let d := Factors.exponential v.exponent (I.field.scale x)
  have pd : 0 < d := Real.exp_pos _
  have fact : v.current I x = I.history.value v.unit x * d := by
    rw [Width.current_product, RealPacketField.monomial, exponentCoordinates_ofCoordinates]
    rfl
  change |x slot| ≤ _ * Factors.exponential (halfExponent v.exponent) (I.field.scale x) ^ 2
  change x slot = v.current I x ^ power * u i at hi
  rw [hi, fact, Factors.exponential_half, abs_mul, abs_pow, abs_mul, abs_of_pos pd, mul_pow]
  calc
    _ ≤ ((|c| + 1) ^ power * d) * (|a| + 1) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu.le _)
        (pow_le_of_le_one pd.le hm hp.ne') (by positivity) (by positivity))
        ha.le (abs_nonneg _) (by positivity)
    _ = _ := by unfold d; ring

theorem transverse_taylor_limit (h : I.Earlier E) (g : I.Earlier Z)
    (calculus : Packages.FormulaPacketClosure source)
    (reg : v.Regular I) (hp : 0 < power) (limit : Tendsto u atTop (𝓝 a))
    (moderate : Factors.moderate γ (I.field.scale ∘ I.inputAt E h ∘ E.anchors.point)
      (monomialValue I.field v.exponent ∘ I.inputAt E h ∘ E.anchors.point))
    (equation : ∀ᶠ i in atTop, I.inputAt Z g (Z.anchors.point i) slot =
      v.current I (I.inputAt Z g (Z.anchors.point i)) ^ power * u i)
    (hd : 0 < depth) :
    let f := monomialValue I.field γ
    let x := I.inputAt Z g ∘ Z.anchors.point
    Tendsto (fun i => (reverseTaylor slot depth f (x i) / f (x i) - 1) /
      monomialValue I.field (halfExponent v.exponent) (x i)) atTop (𝓝 0) := by
  obtain ⟨D, hD, size⟩ := g.transverse_size calculus reg hp limit equation
  have moved := h.transport_moderate g moderate
  have smaller := Factors.moderate.half (ν := v.exponent)
    (u := I.field.scale ∘ I.inputAt Z g ∘ Z.anchors.point) moved
  exact g.relative_taylor_limit calculus.2.2.2 (g.strict_decay (halfExponent_pos v.strict))
    (Eventually.of_forall fun _ => Real.exp_pos _) smaller slot hD size hd

#print axioms transverse_size
#print axioms transverse_taylor_limit

end Hilbert16.CleanRoom.Endpoint.Earlier
