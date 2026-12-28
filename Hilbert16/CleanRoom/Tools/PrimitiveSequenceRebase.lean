import Hilbert16.Blueprint.FlagCalculus.BackgroundReevaluation
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.FlagSequences.BackgroundStability
import Hilbert16.PositivePackets.Pending.FixedOrdinaryRegimeTargets
/-! Recompute a saturated extension at earlier reference inputs.
The free inputs differ by bounded absolute amounts; the dependent
scales are reevaluated with the actual new bounded backgrounds.
Source: `02-flags.tex:192–259`, `04-calculus.tex:1121–1135`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

open private Hilbert16.PositivePackets.exists_heightSeparated_subsequence
  Hilbert16.PositivePackets.bounded_background_saturation_cut
  from Hilbert16.PositivePackets.Pending.FixedOrdinaryRegimeTargets

/-- The extension can be based on a different bounded background
sequence and bounded displacements of its free scales. No packet
or retest of a primitive library is assumed to construct the flag. -/
theorem saturated_rebase {m k : ℕ} {F : FlagSignature m k} (S : FlagSequence F)
    (sat : Saturated S) (free : ℕ → Space k) (bg : ℕ → Space m)
    (positive : ∀ a i, 0 < free a i) (E M : ℝ) (E0 : 0 ≤ E) (M0 : 0 ≤ M)
    (near : ∀ a i, |free a i - S.scale a (F.freeNode i)| ≤ E)
    (oldBg : ∀ a i, |S.background a i| ≤ M) (newBg : ∀ a i, |bg a i| ≤ M) :
    ∃ (s : ℕ → ℕ) (Q : FlagSequence F), StrictMono s ∧ Saturated Q ∧
      (∀ a i, Q.scale a (F.freeNode i) = free (s a) i) ∧
      (∀ a i, Q.background a i = bg (s a) i) := by
  classical
  let e (a : ℕ) := freeShift F (fun i => free a i - S.scale a (F.freeNode i))
  have he (a : ℕ) (i : Fin m) : |e a i| ≤ E := abs_freeShift_le E0 (near a) i
  let adj (a : ℕ) (i : Fin m) := bg a i + ∑ j, F.coefficient i j * e a j
  let w (a : ℕ) := S.backgroundVariation.scale a (adj a)
  let u (a : ℕ) := w a + e a
  let cc : ℝ := ∑ i, ∑ j, |F.coefficient i j|
  have cc0 : 0 ≤ cc := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let L := M + cc * E
  have L0 : 0 ≤ L := add_nonneg M0 (mul_nonneg cc0 E0)
  have bgBound (a : ℕ) (i : Fin m) : |bg a i| ≤ L :=
    (newBg a i).trans (le_add_of_nonneg_right (mul_nonneg cc0 E0))
  have adjBound (a : ℕ) (i : Fin m) : |adj a i| ≤ L := by
    have bound : |∑ j, F.coefficient i j * e a j| ≤ cc * E := by
      calc |∑ j, F.coefficient i j * e a j| ≤ ∑ j, |F.coefficient i j * e a j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |F.coefficient i j| * E := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he a j) (abs_nonneg _)
        _ = (∑ j, |F.coefficient i j|) * E := (Finset.sum_mul _ _ _).symm
        _ ≤ cc * E := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun i => ∑ j, |F.coefficient i j|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)) E0
    exact (abs_add_le _ _).trans (add_le_add (newBg a i) bound)
  have wFree (a : ℕ) (i : Fin k) : w a (F.freeNode i) = S.scale a (F.freeNode i) :=
    S.backgroundVariation.free_fixed a _ i
  have uFree (a : ℕ) (i : Fin k) : u a (F.freeNode i) = free a i := by
    change w a (F.freeNode i) + freeShift F (fun i => free a i - S.scale a (F.freeNode i)) (F.freeNode i) = _
    rw [wFree, freeShift_free]
    ring
  have uDep (a : ℕ) (i : Fin m) (fresh : i ∉ range F.freeNode) : u a i = w a i := by
    change w a i + freeShift F (fun i => free a i - S.scale a (F.freeNode i)) i = _
    rw [freeShift_dependent _ fresh, add_zero]
  have wPos (a : ℕ) (i : Fin m) : 0 < w a i := S.backgroundVariation.positive _ _ _
  have uPos (a : ℕ) (i : Fin m) : 0 < u a i := by
    by_cases h : i ∈ range F.freeNode
    · obtain ⟨j,rfl⟩ := h
      rw [uFree]; exact positive a j
    · rw [uDep a i h]; exact wPos a i
  have wLog (a : ℕ) (i : Fin m) (dep : i ∉ range F.freeNode) :
      Real.log (w a i) = ∑ j, F.coefficient i j * w a j + adj a i :=
    S.backgroundVariation.dependent a _ i dep
  have uLog (a : ℕ) (i : Fin m) (dep : i ∉ range F.freeNode) :
      Real.log (u a i) = ∑ j, F.coefficient i j * u a j + bg a i := by
    rw [uDep a i dep, wLog a i dep]
    simp only [u, adj, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  let pair : ℕ → Space m × Space m := fun a => (bg a, adj a)
  have compact : ∀ a, pair a ∈ Metric.closedBall (0 : Space m) L ×ˢ Metric.closedBall 0 L := by
    intro a
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg L0]
      exact fun i => by rw [Real.norm_eq_abs]; exact bgBound a i
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg L0]
      exact fun i => by rw [Real.norm_eq_abs]; exact adjBound a i
  obtain ⟨limit, _, s, hs, convergence⟩ :=
    ((isCompact_closedBall (0 : Space m) L).prod (isCompact_closedBall 0 L)).tendsto_subseq compact
  have convU : Tendsto (bg ∘ s) atTop (𝓝 limit.1) := (continuous_fst.tendsto _).comp convergence
  have convW : Tendsto (adj ∘ s) atTop (𝓝 limit.2) := (continuous_snd.tendsto _).comp convergence
  have test : Tendsto (fun a : ℕ => (a,adj a)) atTop (backgroundVariationFilter m L) :=
    tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall adjBound))
  obtain ⟨stable⟩ := Hilbert16.Blueprint.Packages.flag_bounded_background_stability_proof S sat S.backgroundVariation
  have divW (i : Fin m) : Tendsto (fun a => w a i) atTop atTop := (stable.divergent L L0 i).comp test
  have sepW (i j : Fin m) (lt : i < j) : Tendsto (fun a => w a j / w a i) atTop (𝓝 0) :=
    (stable.separated L L0 i j lt).comp test
  have divU (i : Fin m) : Tendsto (fun a => u a i) atTop atTop := by
    refine tendsto_atTop_mono (fun a => ?_) (tendsto_atTop_add_const_right atTop (-E) (divW i))
    change w a i + -E ≤ w a i + e a i
    linarith [neg_le_of_abs_le (he a i)]
  have sepU (i j : Fin m) (lt : i < j) : Tendsto (fun a => u a j / u a i) atTop (𝓝 0) :=
    tendsto_ratio_shift (divW i) (divW j) (fun a => he a i) (fun a => he a j) (sepW i j lt)
  let raw : FlagSequence F := {
    scale := u ∘ s
    positive := fun a i => uPos (s a) i
    diverges := fun i => (divU i).comp hs.tendsto_atTop
    hierarchy := fun i j lt => (sepU i j lt).comp hs.tendsto_atTop
    background := bg ∘ s
    backgroundLimit := limit.1
    background_converges := convU
    exact_dependency := fun a i => uLog (s a) i }
  let rawW : FlagSequence F := {
    scale := w ∘ s
    positive := fun a i => wPos (s a) i
    diverges := fun i => (divW i).comp hs.tendsto_atTop
    hierarchy := fun i j lt => (sepW i j lt).comp hs.tendsto_atTop
    background := adj ∘ s
    backgroundLimit := limit.2
    background_converges := convW
    exact_dependency := fun a i => wLog (s a) i }
  obtain ⟨t,ht,heights⟩ := Hilbert16.PositivePackets.exists_heightSeparated_subsequence raw
  let sub := s ∘ t
  have strict : StrictMono sub := hs.comp ht
  let old := S.reindex sub strict
  let new := raw.reindex t ht
  let newW := rawW.reindex t ht
  have anchorBound (a : ℕ) (i : Fin m) : |old.background a i| ≤ L :=
    (oldBg (sub a) i).trans (le_add_of_nonneg_right (mul_nonneg cc0 E0))
  have reevaluate (a : ℕ) : newW.scale a = old.backgroundVariation.scale a (newW.background a) :=
    old.backgroundVariation.unique_scales a _ _ (fun i => wPos (sub a) i)
      (fun i => wFree (sub a) i) (fun i h => wLog (sub a) i h)
  obtain ⟨stable'⟩ := Hilbert16.Blueprint.Packages.flag_bounded_background_stability_proof
    old (sat.reindex sub strict) old.backgroundVariation
  have cut := Hilbert16.PositivePackets.bounded_background_saturation_cut old
    (sat.reindex sub strict) old.backgroundVariation stable' newW L L0 anchorBound
    (fun a i => adjBound (sub a) i) reevaluate
  have divNewW (i : Fin m) : Tendsto (fun a => newW.scale a i) atTop atTop := newW.diverges i
  have divNew (i : Fin m) : Tendsto (fun a => new.scale a i) atTop atTop := new.diverges i
  have saturated : Saturated new := by
    refine ⟨heights,fun i j hi hj hclass => ?_⟩
    have depEq : ∀ a, new.scale a i = newW.scale a i := fun a => uDep (sub a) i hi
    have freeEq : ∀ a, new.scale a j = newW.scale a j + e (sub a) j := fun a => rfl
    have classW : SameHeight newW i j := by
      obtain ⟨⟨N,hN⟩,⟨N',hN'⟩⟩ := hclass
      refine ⟨⟨N+1,?_⟩,⟨N'+1,?_⟩⟩
      · filter_upwards [hN,(divNewW j).eventually_ge_atTop E] with a ha hb
        rw [← depEq, Function.iterate_succ_apply]
        refine ha.trans (Real.exp_monotone.iterate N ?_)
        rw [freeEq]
        exact (by linarith [le_abs_self (e (sub a) j),he (sub a) j] :
          newW.scale a j + e (sub a) j ≤ newW.scale a j + E).trans (le_exp_of_large hb E0)
      · filter_upwards [hN',(divNew j).eventually_ge_atTop E] with a ha hb
        rw [← depEq, Function.iterate_succ_apply']
        have step : newW.scale a j ≤ new.scale a j + E := by
          rw [freeEq]; linarith [neg_abs_le (e (sub a) j),he (sub a) j]
        exact step.trans ((le_exp_of_large hb E0).trans (Real.exp_monotone ha))
    obtain ⟨lt,tend⟩ := cut i j hi hj classW
    refine ⟨lt,?_⟩
    have t := tendsto_log_ratio_shift (divNewW i) (divNewW j) (fun a => he (sub a) j) tend
    refine t.congr fun a => ?_
    rw [depEq a,freeEq a]
  exact ⟨sub,new,strict,saturated,fun a i => uFree (sub a) i,fun _ _ => rfl⟩

#print axioms saturated_rebase

end Hilbert16.CleanRoom
