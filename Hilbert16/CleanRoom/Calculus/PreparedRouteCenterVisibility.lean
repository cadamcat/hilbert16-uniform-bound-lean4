import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Recursion
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The transverse width of a selected nonzero prepared center call -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PreparedCenterLine

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Q : RealPacketField Tag F n b} {W : PacketRegimeWitness Q.core}
  {j : Fin n} {p l : ℕ} {samples : ℕ → ℝ} (C : PreparedCenterLine Q W j p l samples)

def reindex (t : ℕ → ℕ) (ht : StrictMono t) : PreparedCenterLine Q W j p l (samples ∘ t) where
  clock := C.clock ∘ t
  strict := C.strict.comp ht
  center := C.center ∘ t
  step := C.step ∘ t
  actual := fun a => C.actual (t a)
  small := C.small.comp ht.tendsto_atTop
  segment := fun a => C.segment (t a)
  bound := ⟨C.bound.choose, ht.tendsto_atTop.eventually C.bound.choose_spec⟩
  gap := fun a => C.gap (t a)
  top := ⟨C.top.choose, C.top.choose_spec.1, C.top.choose_spec.2.comp ht.tendsto_atTop⟩
  sample := fun a => C.sample (t a)

/-- Exact zeros with eventually nonzero derivative select a numerical
width on the actual center clock. Its power bounds the even sum below
before any fitted chart is chosen. Source: `05-elimination.tex:737–784,818–869`. -/
theorem exact_visible_clock (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l)
    (positive : 0 < l) (zeros : ∀ a, Q.value (W.point a) = 0)
    (nonzero : ∀ᶠ a in atTop, C.transverse a ≠ 0)
    (decays : Tendsto C.transverse atTop (𝓝 0)) :
    ∃ (t : ℕ → ℕ) (grows : StrictMono t) (width : NumericalWidth) (K : ℝ),
      0 < K ∧ (∀ a, width.value a = |C.transverse (t a)|) ∧
        (∀ a, width.value a ^ (2 * l) ≤ K * |samples (t a)|) ∧ Visible width (samples ∘ t) := by
  have absDecay : Tendsto (fun a => |C.transverse a|) atTop (𝓝 0) := by
    simpa only [abs_zero] using decays.abs
  have small : ∀ᶠ a in atTop, |C.transverse a| < 1 := absDecay.eventually (gt_mem_nhds one_pos)
  obtain ⟨N, late⟩ := eventually_atTop.mp (nonzero.and small)
  let shift (a : ℕ) := a + N
  have grow : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
  let D := C.reindex shift grow
  have nz (a : ℕ) : D.transverse a ≠ 0 := (late (shift a) (Nat.le_add_left _ _)).1
  obtain ⟨K, hK, cofinal⟩ := D.exact_center_power_frequently high multiple positive zeros nz
  obtain ⟨s, hs, paid⟩ := extraction_of_frequently_atTop cofinal
  let t := shift ∘ s
  have ht := grow.comp hs
  let width : NumericalWidth :=
    ⟨fun a => |C.transverse (t a)|, fun a => abs_pos.mpr (nz (s a)),
      fun a => (late (t a) (Nat.le_add_left _ _)).2.le, absDecay.comp ht.tendsto_atTop⟩
  refine ⟨t, ht, width, K, hK, fun _ => rfl, paid, 2 * l + 1, by omega, ?_⟩
  have decay : Tendsto (fun a => K * width.value a) atTop (𝓝 0) := by
    simpa only [mul_zero] using width.tends_zero.const_mul K
  filter_upwards [decay.eventually (gt_mem_nhds one_pos)] with a small
  change width.value a ^ (2 * l + 1) ≤ |samples (t a)|
  calc
    width.value a ^ (2 * l + 1) = width.value a * width.value a ^ (2 * l) := by rw [pow_succ, mul_comm]
    _ ≤ width.value a * (K * |samples (t a)|) := mul_le_mul_of_nonneg_left (paid a) (width.positive a).le
    _ = (K * width.value a) * |samples (t a)| := by ring
    _ ≤ |samples (t a)| := mul_le_of_le_one_left (abs_nonneg _) small.le

#print axioms exact_visible_clock

end Hilbert16.CleanRoom.PreparedCenterLine
