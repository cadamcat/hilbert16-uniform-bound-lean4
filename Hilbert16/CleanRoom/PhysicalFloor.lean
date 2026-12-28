import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthContraction
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The promoted physical coordinate as a floor at its center

Fix the physical point and its records. Passing to the zero
section moves just the transverse coordinate. Contraction of
the positive width compares its new value to the exact absolute
value at the physical input.
Source: `05-elimination.tex:120–135,593–605,731–748,836–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V W : Endpoint source}
  {R : FloorPlan I} {B : Segment X I V} {δ : NumericalWidth}

theorem realizes_of_half (small : ∀ᶠ a in atTop,
    dist (R.value a) (δ.value (B.clock (R.extension.subsequence a))) ≤
      δ.value (B.clock (R.extension.subsequence a)) / 2) : R.Realizes B δ := by
  let z := δ.value ∘ B.clock ∘ R.extension.subsequence
  have limit : Tendsto z atTop (𝓝 0) :=
    δ.tends_zero.comp (B.clock_strict.comp R.extension.strictMono).tendsto_atTop
  have upper : Tendsto (fun a => 2 * z a) atTop (𝓝 0) := by
    simpa only [mul_zero] using limit.const_mul 2
  have bound : ∀ᶠ a in atTop, z a / 2 ≤ R.value a ∧ R.value a ≤ 2 * z a := by
    filter_upwards [small] with a ha
    change dist (R.value a) (z a) ≤ z a / 2 at ha
    rw [Real.dist_eq, abs_le] at ha
    have pos : 0 < z a := δ.positive _
    constructor <;> linarith
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun a => (R.positive a).le) (bound.mono fun _ h => h.2),
    1/2,2,by norm_num,by norm_num,?_⟩
  filter_upwards [bound,limit.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with a ha far
  change 1 / 2 * |Real.log (z a)| ≤ |Real.log (R.value a)| ∧
    |Real.log (R.value a)| ≤ 2 * |Real.log (z a)|
  have pos : 0 < z a := δ.positive _
  have now := R.positive a
  have l : z a ^ 2 ≤ R.value a := by nlinarith [ha.1]
  have r : R.value a ^ 2 ≤ z a := by nlinarith [ha.2]
  have left := Real.log_le_log (pow_pos pos 2) l
  have right := Real.log_le_log (pow_pos now 2) r
  rw [Real.log_pow] at left right
  rw [abs_of_nonpos (Real.log_nonpos pos.le (by linarith)),
    abs_of_nonpos (Real.log_nonpos now.le (by linarith [ha.2]))]
  norm_num at left right
  constructor <;> linarith

theorem close_at_section (calculus : Packages.FormulaPacketClosure source)
    {w : StageWidth W} (reg : w.Regular W)
    {x y : ℕ → Space (W.n + W.k)} {s : ℕ → ℕ}
    (tr : Tracks W.anchors.point W.b x s)
    (inside : ∀ᶠ a in atTop, x a ∈ W.field.core.realDomain)
    (free : ∀ᶠ a in atTop, y a ∈ frozenSlice id x a)
    (physical : ∀ᶠ a in atTop, w.current W (x a) =
      δ.value (B.clock (R.extension.subsequence a)))
    (sectionValue : ∀ᶠ a in atTop, w.current W (y a) = R.value a)
    (shift : ∀ᶠ a in atTop, dist (y a) (x a) ≤
      δ.value (B.clock (R.extension.subsequence a))) :
    ∀ᶠ a in atTop, dist (R.value a) (δ.value (B.clock (R.extension.subsequence a))) ≤
      δ.value (B.clock (R.extension.subsequence a)) / 2 := by
  have near : Tendsto (fun a => y a - x a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (δ.tends_zero.comp (B.clock_strict.comp R.extension.strictMono).tendsto_atTop)
    exact shift.mono fun a h => (dist_eq_norm (y a) (x a)).symm.trans_le h
  have cmp := reg.contract calculus (power := 1) one_pos tr inside free near
    (tendsto_const_nhds (x := (1 : ℝ)))
  filter_upwards [cmp,physical,sectionValue,shift] with a ha hx hy moved
  rw [pow_one, pow_one, mul_one, mul_one, hx, hy] at ha
  exact ha.trans (div_le_div_of_nonneg_right moved (by norm_num))

theorem realizes_at_section (calculus : Packages.FormulaPacketClosure source)
    {w : StageWidth W} (reg : w.Regular W)
    {x y : ℕ → Space (W.n + W.k)} {s : ℕ → ℕ}
    (tr : Tracks W.anchors.point W.b x s)
    (inside : ∀ᶠ a in atTop, x a ∈ W.field.core.realDomain)
    (free : ∀ᶠ a in atTop, y a ∈ frozenSlice id x a)
    (physical : ∀ᶠ a in atTop, w.current W (x a) =
      δ.value (B.clock (R.extension.subsequence a)))
    (sectionValue : ∀ᶠ a in atTop, w.current W (y a) = R.value a)
    (shift : ∀ᶠ a in atTop, dist (y a) (x a) ≤
      δ.value (B.clock (R.extension.subsequence a))) : R.Realizes B δ :=
  realizes_of_half (close_at_section calculus reg tr inside free physical sectionValue shift)

#print axioms close_at_section
#print axioms realizes_of_half
#print axioms realizes_at_section

end Hilbert16.CleanRoom.FloorPlan
