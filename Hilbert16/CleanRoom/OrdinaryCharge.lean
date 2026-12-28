import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitPureWidth
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.WidthScale
/-! # The same divisor power on ordinary variations

Remove the bounded regular unit at the original hit and compare
exponent vectors. The same order inequality holds on each
continuation of the new chart. Reinstating its unit costs one
further power. No ratio of widths at different ordinary points
is used.
Source: `05-elimination.tex:120–131,156–173,283–302,439–450`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Factors.transfer_lower {m M N K K' : ℕ} {F : FlagSignature M K} {G : FlagSignature N K'}
    (A : FlagSequence F) (B : FlagSequence G)
    {u v : ℕ → Space m} (hm : m = M) (hn : m = N)
    (left : ∀ t j, u t j = A.scale t (Fin.cast hm j))
    (right : ∀ t j, v t j = B.scale t (Fin.cast hn j)) {γ ν : Space m} {k : ℕ}
    (low : ∀ᶠ i in atTop, exponential ν (u i) ^ k ≤ exponential γ (u i)) :
    ∀ᶠ i in atTop, exponential ν (v i) ^ k ≤ exponential γ (v i) := by
  subst M N
  obtain rfl : u = A.scale := funext fun i => funext (left i)
  obtain rfl : v = B.scale := funext fun i => funext (right i)
  exact exponential_power_transfer A B low

namespace Endpoint.Earlier

variable {T : Type} {m n k B power : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E Z : Endpoint source}
  {γ ν : Space I.m} {v : StageWidth I} (h : I.Earlier E)

theorem scale_positions :
    ∃ same : I.m = E.m, ∀ i j, I.field.scale (I.inputAt E h (E.anchors.point i)) j =
      E.anchors.flag.scale i (Fin.cast same j) := by
  obtain ⟨hm, read⟩ := h.current
  refine ⟨hm.symm, fun i j => ?_⟩
  have eq := read _ (E.anchors.admissible i) (Fin.cast hm.symm j)
  rw [Fin.cast_cast, Fin.cast_eq_self, RealPacketField.scale_eq_real E.field _
    (E.anchors.admissible i)] at eq
  exact eq.trans ((E.field.core.realScale_identity _ (E.anchors.admissible i) _).trans
    (E.anchors.flag_scale i _).symm)

theorem pure_lower_transfer (g : I.Earlier Z)
    (low : ∀ᶠ i in atTop,
      let x := I.inputAt E h (E.anchors.point i)
      monomialValue I.field ν x ^ B ≤ monomialValue I.field γ x) :
    ∀ᶠ i in atTop,
      let x := I.inputAt Z g (Z.anchors.point i)
      monomialValue I.field ν x ^ B ≤ monomialValue I.field γ x := by
  obtain ⟨hm, left⟩ := h.scale_positions
  obtain ⟨hn, right⟩ := g.scale_positions
  exact Factors.transfer_lower E.anchors.flag Z.anchors.flag
    (u := I.field.scale ∘ I.inputAt E h ∘ E.anchors.point)
    (v := I.field.scale ∘ I.inputAt Z g ∘ Z.anchors.point)
    (ν := ν) (γ := γ) (k := B) hm hn left right low

theorem width_power_bounds (calculus : Packages.FormulaPacketClosure source)
    (reg : v.Regular I) (hp : 0 < power) (N : ℕ) :
    ∀ᶠ i in atTop,
      let x := I.inputAt E h (E.anchors.point i)
      let w := v.current I x ^ power
      let d := monomialValue I.field v.exponent x ^ power
      d ^ (N + 1) ≤ w ^ N ∧ w ^ (N + 1) ≤ d ^ N := by
  obtain ⟨c, hc, unit⟩ := h.unit_limit calculus reg
  have small := (h.strict_decay v.strict).pow power
  rw [zero_pow hp.ne'] at small
  have pay := ((unit.pow power).pow (N + 1)).mul small
  rw [mul_zero] at pay
  have first := (unit.pow power).pow N
  filter_upwards [small.eventually_lt first (pow_pos (pow_pos hc _) _),
    pay.eventually (ge_mem_nhds one_pos)] with i hi hi'
  let x := I.inputAt E h (E.anchors.point i)
  let d := monomialValue I.field v.exponent x ^ power
  let a := I.history.value v.unit x ^ power
  have pd : 0 < d := pow_pos (Real.exp_pos _) _
  have fact : v.current I x ^ power = a * d := by
    rw [Width.current_product, RealPacketField.monomial, exponentCoordinates_ofCoordinates, mul_pow]
    rfl
  change d ^ (N + 1) ≤ (v.current I x ^ power) ^ N ∧ (v.current I x ^ power) ^ (N + 1) ≤ d ^ N
  rw [fact, mul_pow, mul_pow, pow_succ' d N, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right hi.le (pow_nonneg pd.le _),
    mul_le_of_le_one_left (pow_nonneg pd.le _) hi'⟩

theorem width_lower_transfer (g : I.Earlier Z)
    (calculus : Packages.FormulaPacketClosure source) (reg : v.Regular I) (hp : 0 < power)
    (low : ∀ᶠ i in atTop,
      let x := I.inputAt E h (E.anchors.point i)
      (v.current I x ^ power) ^ B ≤ monomialValue I.field γ x) :
    ∀ᶠ i in atTop,
      let x := I.inputAt Z g (Z.anchors.point i)
      (v.current I x ^ power) ^ (B + 2) ≤ monomialValue I.field γ x := by
  have before := h.width_power_bounds calculus reg hp B
  have after := g.width_power_bounds calculus reg hp (B + 1)
  have old := (before.and low).mono fun _ hi => hi.1.1.trans hi.2
  simp only [← pow_mul] at old
  have moved := h.pure_lower_transfer (ν := v.exponent) (B := power * (B + 1)) (γ := γ) g old
  filter_upwards [after, moved] with i hi hm
  simp only [pow_mul] at hm
  exact hi.2.trans hm

#print axioms scale_positions
#print axioms pure_lower_transfer
#print axioms width_power_bounds
#print axioms width_lower_transfer

end Endpoint.Earlier
end Hilbert16.CleanRoom
