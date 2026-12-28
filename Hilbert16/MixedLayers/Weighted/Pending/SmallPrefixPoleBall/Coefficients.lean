import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallFalseValueBound
import Hilbert16.MixedLayers.Weighted.Pending.ExtractTransitionRooms
import Hilbert16.MixedLayers.Weighted.Pending.SmallBinTransitionEstimate
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixPoleBall.Near
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section
namespace Hilbert16.MixedLayers
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

open Lean in
local macro "poleHelper% " n:ident : term => do
  let base := Name.mkNum `_private.Hilbert16.MixedLayers.Weighted.Pending.SmallBinTransitionEstimate 0
  pure (mkCIdent (base ++ `Hilbert16.MixedLayers ++ n.getId.eraseMacroScopes))
open Lean in
local macro "poleCauchy%" : term => do
  let base := Name.mkNum `_private.Hilbert16.MixedLayers.Weighted.Pending.ExtractTransitionRooms 0
  pure (mkCIdent (base ++ `Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le))

namespace SmallPrefixPoleBall

set_option maxHeartbeats 1600000 in
theorem coefficient_bound {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν)
    (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ) :
    ∃ (M : ℝ) (N : ℕ), 0 ≤ M ∧
      (β (fastPoleRatio g (fastExtension D)).inverseSlot = 0 → ∀ (p : ℤ) (W δ : ℝ), 1 ≤ W → 0 < δ → δ ≤ 1 →
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
      (∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot) →
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 →
      2 / (3 * smallPoleInverseRadius S ν) ≤ ‖(fastPoleRatio g (fastExtension D)).value y‖ →
      -(9 / 32 * ‖(fastPoleRatio g (fastExtension D)).value y‖) ≤
        ((fastPoleRatio g (fastExtension D)).value y).re →
      3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) / 2 ≤
        ‖(fastPoleRatio g (fastExtension D)).value y‖ →
      ‖(fastPoleRatio g (fastExtension D)).value y‖ ≤ W →
      (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value y) δ →
      ‖smallTaylorCoeff (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p) y β‖ ≤
        M * W ^ N * δ⁻¹ ^ N) := by
  classical
  obtain ⟨M₀, N₀, hM₀, hcoef⟩ := smallValue_false_frozen_bound g G I κ word ν hν
  let Mf : ℝ := (mixedRetainedLatticeBound S ν : ℝ) + 1
  have hMfpos : 0 < Mf := by dsimp [Mf]; positivity
  let ρ : ℝ := κ.slot / (64 * Mf)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity [κ.slot_pos]
  let d := ∑ t, β t
  refine ⟨M₀ * 4 ^ N₀ * ρ⁻¹ ^ d, N₀ + d, by positivity, ?_⟩
  intro hβ p W δ hW hδ hδ1 y hball hslot hinv hbig hsec hlow hCW hsep
  have hW0 : 0 < W := by linarith
  let r := ρ * δ / W
  have hr : 0 < r := by dsimp [r]; positivity
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  let c0 := y.1 i0
  let wide := smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p
  let v := smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p
  have hwide : IsOpen wide := smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p
  have hv : AnalyticOnNhd ℂ v wide := smallValue_analytic_wide G g I κ word ν false p
  let room : Set ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
    {z | (Function.update z.1 i0 c0, z.2) ∈ wide}
  let Gf := fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
    v (Function.update z.1 i0 c0, z.2)
  have hclamp : Continuous (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      (Function.update z.1 i0 c0, z.2)) := (poleHelper% fast_coord_update_continuous) i0 c0
  have hroom : IsOpen room := hwide.preimage hclamp
  have hfreeze : AnalyticOnNhd ℂ (fun z : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
      Function.update z i0 c0) Set.univ := (poleHelper% fast_coord_update_analytic) i0 c0
  have hG : AnalyticOnNhd ℂ Gf room := by
    intro z hz
    have hclampAt : AnalyticAt ℂ (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        (Function.update w.1 i0 c0, w.2)) z :=
      AnalyticAt.prod (AnalyticAt.comp_of_eq (hfreeze z.1 (Set.mem_univ _)) analyticAt_fst rfl) analyticAt_snd
    exact AnalyticAt.comp_of_eq (hv _ hz) hclampAt rfl
  let Mval := M₀ * (2 * W) ^ N₀ * (δ / 2)⁻¹ ^ N₀
  have hpoly : ∀ z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      z.2 = y.2 → (∀ t, ‖z.1 t - y.1 t‖ ≤ r) → z ∈ room ∧ ‖Gf z‖ ≤ Mval := by
    intro z hz2 hdist
    let zz := (Function.update z.1 i0 c0, z.2)
    have hΔ : ∀ t, ‖zz.1 t - y.1 t‖ ≤ κ.slot * δ / (64 * Mf * W) := by
      intro t
      have hr_eq : r = κ.slot * δ / (64 * Mf * W) := by dsimp [r, ρ]; ring_nf
      rw [← hr_eq]
      by_cases ht : t = i0
      · subst ht
        simp [zz, c0]
        exact hr.le
      · simpa only [zz, Function.update_of_ne ht] using hdist t
    obtain ⟨hmem, hinvZ, hR, hre, hbud, hCZ, hsepZ⟩ :=
      near_room g κ I ν p W δ hW hδ hδ1 y zz hball hslot hinv hbig hsec hlow hCW hsep hz2
        (Function.update_self i0 c0 z.1) hΔ
    refine ⟨hmem, ?_⟩
    have hballZ : zz.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) := by rw [hz2]; exact hball
    have hslotZ : ∀ t, ‖zz.1 t‖ ≤ 3 / 2 * κ.slot := by
      intro t
      have h1 := norm_le_norm_add_norm_sub' (zz.1 t) (y.1 t)
      have hMf1 : 1 ≤ Mf := by dsimp [Mf]; have := Nat.cast_nonneg (α := ℝ) (mixedRetainedLatticeBound S ν); linarith
      have hstep : κ.slot * δ / (64 * Mf * W) ≤ κ.slot / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 1 ≤ Mf * W := one_le_mul_of_one_le_of_one_le hMf1 hW
        nlinarith [κ.slot_pos]
      linarith [hΔ t, hslot t]
    exact hcoef p (2 * W) (δ / 2) (by linarith) (by positivity) (by linarith) zz hballZ hslotZ hinvZ hR hre hbud hCZ hsepZ
  have hywide : y ∈ wide := by
    have hy := (hpoly y rfl (fun t => by simpa using hr.le)).1
    have hupdate : Function.update y.1 i0 c0 = y.1 := Function.update_eq_self i0 y.1
    simpa only [room, Set.mem_setOf_eq, hupdate] using hy
  have hcf := poleCauchy% hroom hG hr hpoly β
  have hfr := (poleHelper% smallTaylorCoeff_freeze_coord) hwide hv i0 c0 hywide rfl β hβ
  change smallTaylorCoeff Gf y β = smallTaylorCoeff v y β at hfr
  rw [hfr] at hcf
  refine hcf.trans (le_of_eq ?_)
  dsimp only [Mval, r, d]
  have h4 : (4 : ℝ) ^ N₀ = 2 ^ N₀ * 2 ^ N₀ := by rw [← mul_pow]; norm_num
  simp only [inv_div, div_eq_mul_inv, mul_inv, inv_inv, mul_pow, pow_add, h4]
  ring

end SmallPrefixPoleBall
end Hilbert16.MixedLayers
