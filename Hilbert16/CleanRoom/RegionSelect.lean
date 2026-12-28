import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionInside
/-! # Limits of analytic arguments through the common inputs

A coordinate selection that carries the anchors of a later chart to those
of an earlier one, and its power regions into the earlier ones, carries
the limits and the growth of the analytic arguments of a formula: the
re-indexed formula, read through the selection, has the same limits and
grows with no loss. Source: `05-elimination.tex:319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Growth with no loss is pulled back along maps whose derivatives of
positive order grow with no loss. -/
theorem GrowIn.comp_right_d {N M : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ}
    {slice : ℕ → Set (Space N)} {a' : ℕ → Space M} {power' : ℕ} {slice' : ℕ → Set (Space M)}
    {order : ℕ} {f : ℕ → Space M → ℝ} {Φ : ℕ → Space N → Space M}
    (h : GrowIn a' ρ power' slice' order 0 f)
    (grow : ∀ l, GrowDIn a ρ power slice order 0 (fun i x => Φ i x l))
    (maps : MapsRegions a ρ power slice a' power' slice' Φ)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order 0 (fun i x => f i (Φ i x)) := by
  have hN : NearIn a' ρ power' slice' order 0 f (fun _ _ => 0) := by
    obtain ⟨c, K, hc, hK, ev⟩ := h
    refine ⟨c, K, hc, hK, ev.mono fun i hi x hx => ⟨(hi x hx).1, contDiffAt_const, fun j hj => ?_⟩⟩
    have e := (hi x hx).2 j hj
    simpa only [pow_zero, mul_one, sub_zero] using e
  obtain ⟨c, K, hc, hK, ev⟩ := hN.comp_right' grow maps (by simp) unit
  refine ⟨c, K, hc, hK, ev.mono fun i hi x hx => ⟨(hi x hx).1, fun j hj => ?_⟩⟩
  have e := (hi x hx).2.2 j hj
  simpa only [Nat.zero_sub, pow_zero, mul_one, sub_zero, mul_zero] using e

namespace PacketFormula

variable {count n n' m k k' : ℕ}

/-- The limits and growth of the analytic arguments pass through a
selection of the common inputs. -/
theorem LimitsIn.select {σ : Fin n → Fin n'} {τF : Fin k → Fin k'}
    (hσ : Function.Injective σ) (hτ : Function.Injective τF)
    {a : ℕ → Space (n' + k')} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (n' + k'))}
    {a' : ℕ → Space (n + k)} {power' : ℕ} {slice' : ℕ → Set (Space (n + k))}
    {base : ℕ → Fin count → Space (n + k) → ℝ} {scale : ℕ → Space (n + k) → Space m}
    (anchor : ∀ᶠ i in atTop, Hilbert16.CleanRoom.select σ τF (a i) = a' i)
    (maps : MapsRegions a ρ power slice a' power' slice' fun _ => Hilbert16.CleanRoom.select σ τF)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∀ f : PacketFormula count n m k, LimitsIn a' ρ power' slice' base scale f →
      LimitsIn a ρ power slice (fun i l => base i l ∘ Hilbert16.CleanRoom.select σ τF)
        (fun i => scale i ∘ Hilbert16.CleanRoom.select σ τF) (f.map id σ τF id)
  | .base _, _ => trivial
  | .ordinary _, _ => trivial
  | .const _, _ => trivial
  | .monomial _, _ => trivial
  | .add f g, h => ⟨LimitsIn.select hσ hτ anchor maps unit f h.1,
      LimitsIn.select hσ hτ anchor maps unit g h.2⟩
  | .mul f g, h => ⟨LimitsIn.select hσ hτ anchor maps unit f h.1,
      LimitsIn.select hσ hτ anchor maps unit g h.2⟩
  | .deriv _ f, h => LimitsIn.select hσ hτ anchor maps unit f h
  | .freeDeriv _ f, h => LimitsIn.select hσ hτ anchor maps unit f h
  | .analytic s G U args, ⟨hargs, hU, hG, w, hw, lim, grow⟩ => by
    have e : ∀ i l, eval (fun j => base i j ∘ Hilbert16.CleanRoom.select σ τF)
        (scale i ∘ Hilbert16.CleanRoom.select σ τF) ((args l).map id σ τF id) =
        eval (base i) (scale i) (args l) ∘ Hilbert16.CleanRoom.select σ τF := fun i l =>
      eval_select hσ hτ (base i) (scale i) (args l)
    refine ⟨fun l => LimitsIn.select hσ hτ anchor maps unit (args l) (hargs l), hU, hG, w, hw,
      ?_, fun l => ?_⟩
    · refine lim.congr' ?_
      filter_upwards [anchor] with i hi
      funext l
      show eval (base i) (scale i) (args l) (a' i) = eval (fun j => base i j ∘
        Hilbert16.CleanRoom.select σ τF) (scale i ∘ Hilbert16.CleanRoom.select σ τF)
          ((args l).map id σ τF id) (a i)
      rw [e i l, Function.comp_apply, hi]
    · have g := GrowIn.comp_right_d (grow l)
        (fun j => GrowDIn.of_clm ((ContinuousLinearMap.proj j).comp
          (Hilbert16.CleanRoom.select σ τF))) maps unit
      refine (congrArg (GrowIn a ρ power slice 1 0) ?_).mpr g
      funext i x
      rw [e i l]
      rfl

end PacketFormula

#print axioms GrowIn.comp_right_d
#print axioms PacketFormula.LimitsIn.select

end Hilbert16.CleanRoom
