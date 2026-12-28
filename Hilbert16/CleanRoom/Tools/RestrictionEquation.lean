import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ScalarReadback
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The limiting ordinary equation in a regular coordinate replacement -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

namespace Move

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

/-- An ordinary limiting germ is pulled back by the actual move. -/
theorem slots_real_coefficient (M : Move b c) (Y : Fin (d + 1) → RealPacketField Tag F n b)
    (ok : (M.calculate Y).isSome) (i : Fin (d + 1))
    {g : Space n → ℝ} {a : AnalyticAt ℝ g b}
    {g' : Space l → ℝ} {a' : AnalyticAt ℝ g' c}
    (eq : g' = g ∘ M.ordinary) (sign : Bool)
    (coeff : ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g a) :
    ((M.slots Y ok i).core.tree.array sign).coeff 0 = realCoefficientGerm g' a' := by
  have read := (((M.calculate Y).get ok).property.2 i).2.2.2.2.2.2.2.2.2.1 sign 0
  rw [coeff] at read
  apply Subtype.ext
  change (((((M.calculate Y).get ok).val i).tree.array sign).coeff 0 : Germ (𝓝 c) ℂ) = _
  rw [read]
  have out : ((Quotient.out ((realCoefficientGerm g a) : Germ (𝓝 b) ℂ) : Space n → ℂ) :
      Germ (𝓝 b) ℂ) = (realCoefficientGerm g a : Germ (𝓝 b) ℂ) := Quotient.out_eq _
  have near : (Quotient.out (realCoefficientGerm g a : Germ (𝓝 b) ℂ)) =ᶠ[𝓝 b]
      (fun x => (g x : ℂ)) := Germ.coe_eq.mp out
  subst g'
  exact Germ.coe_eq.mpr (M.ordinary_tendsto.eventually near)

end Move

namespace PacketFormula

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core)

theorem const_coefficient (v : ℝ) {R : RealPacketField Tag F n b}
    (h : interpret Y A (.const v) = some R) (sign : Bool) :
    (R.core.tree.array sign).coeff 0 = realCoefficientGerm (fun _ : Space n => v) analyticAt_const := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp h
  exact const_coefficient_on Y v computed sign

end PacketFormula

namespace Replacement

open PacketFormula

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {c : Space (n + 2)}
  (Y : Fin (d + 1) → RealPacketField Tag F (n + 2) c)
  (A : PacketRegimeWitness (Y 0).core)

theorem regularEquation_positive (pos : (Y (Fin.last d)).Positive)
    {R : RealPacketField Tag F (n + 2) c}
    (h : interpret Y A (regularEquation d n m k) = some R) : R.Positive := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp h
  let S := CurrentState.initial Y A
  obtain ⟨X, Z, hX, hZ, formal⟩ := add_read Y computed
  obtain ⟨C, W, hC, hW, prod⟩ := mul_read Y hZ
  let past := CurrentState.Change.thenChange S X.change C.change
  have Wpos : (W.result C.change.next).Positive := by
    change (W.result C.change.next).core.tree.array.IsPositive
    have same : (W.result C.change.next).core.tree = (Y (Fin.last d)).core.tree := base_tree_on Y past _ hW
    rw [same]
    exact pos
  exact positive_of_add formal (fun side μ lt => (ordinary_coefficients_on Y _ hX).2 side μ lt.ne)
    (positive_of_mul prod (positive_const_on Y (-1) hC) Wpos)

theorem regularEquation_coefficient
    (pos : (Y (Fin.last d)).Positive) {g : Space (n + 2) → ℝ} (an : AnalyticAt ℝ g c)
    (coeff : ∀ sign, ((Y (Fin.last d)).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    {R : RealPacketField Tag F (n + 2) c}
    (h : interpret Y A (regularEquation d n m k) = some R) (sign : Bool) :
    (R.core.tree.array sign).coeff 0 =
      realCoefficientGerm (fun t => t (fresh n) - g t)
        (((ContinuousLinearMap.proj (fresh n) : Space (n + 2) →L[ℝ] ℝ).analyticAt c).sub an) := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp h
  let S := CurrentState.initial Y A
  obtain ⟨left, right, hX, hZ, formal⟩ := add_read Y computed
  obtain ⟨constant, base, hC, hW, prod⟩ := mul_read Y hZ
  let X := left.result S
  let Z := right.result left.change.next
  let C := constant.result left.change.next
  let past := CurrentState.Change.thenChange S left.change constant.change
  have stored : (base.result constant.change.next).core.tree = (Y (Fin.last d)).core.tree :=
    base_tree_on Y past _ hW
  have constPos := positive_const_on Y (-1) hC
  have added := formal sign
  change ((out.result S).core.tree.array sign).toHahnSeries =
    (X.core.tree.array sign).toHahnSeries + (Z.core.tree.array sign).toHahnSeries at added
  change ((out.result S).core.tree.array sign).toHahnSeries.coeff 0 = _
  rw [added, HahnSeries.coeff_add]
  have prod0 : (Z.core.tree.array sign).coeff 0 =
      (C.core.tree.array sign).coeff 0 * ((Y (Fin.last d)).core.tree.array sign).coeff 0 := by
    change (Z.core.tree.array sign).toHahnSeries.coeff 0 =
      (C.core.tree.array sign).toHahnSeries.coeff 0 * ((Y (Fin.last d)).core.tree.array sign).toHahnSeries.coeff 0
    have prod' := prod sign
    change (Z.core.tree.array sign).toHahnSeries = (C.core.tree.array sign).toHahnSeries *
      ((base.result constant.change.next).core.tree.array sign).toHahnSeries at prod'
    rw [prod', stored]
    simpa only [neg_zero] using (complementary_orders (C.core.tree.array sign).toHahnSeries
      ((Y (Fin.last d)).core.tree.array sign).toHahnSeries 0 (fun ν hv => constPos sign ν hv)
      (by rw [neg_zero]; exact fun ν hv => pos sign ν hv)).2
  change (X.core.tree.array sign).coeff 0 + (Z.core.tree.array sign).coeff 0 = _
  rw [prod0, const_coefficient_on Y _ hC sign, coeff sign, (ordinary_coefficients_on Y _ hX).1 sign]
  apply Subtype.ext
  change ((fun t : Space (n + 2) => (t (fresh n) : ℂ)) : Germ (𝓝 c) ℂ) +
    ((fun _ : Space (n + 2) => (-1 : ℝ) : Space (n + 2) → ℝ) |>
      fun f => ((fun t => (f t : ℂ)) : Germ (𝓝 c) ℂ)) *
    ((fun t => (g t : ℂ)) : Germ (𝓝 c) ℂ) =
    ((fun t => ((t (fresh n) - g t : ℝ) : ℂ)) : Germ (𝓝 c) ℂ)
  rw [← Germ.coe_mul, ← Germ.coe_add]
  apply Germ.coe_eq.mpr
  filter_upwards with t
  simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_sub]
  ring

end Replacement

#print axioms Move.slots_real_coefficient
#print axioms Replacement.regularEquation_coefficient

end Hilbert16.CleanRoom
