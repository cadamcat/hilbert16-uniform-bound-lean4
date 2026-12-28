import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveRoomFacts
/-! # The working room of a passive extension -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint

private theorem passivePartC_continuous (n q : ℕ) :
    Continuous (passivePartC : ComplexSpace (n + q) → ComplexSpace q) :=
  continuous_pi fun j => continuous_apply (Fin.natAdd n j)

private theorem passiveOrdinaryProjection_combo {n q : ℕ} (a b : ℝ)
    (x y : ComplexSpace (n + q)) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q (a • x + b • y) =
      a • passiveOrdinaryProjection (𝕜 := ℂ) n q x +
        b • passiveOrdinaryProjection (𝕜 := ℂ) n q y := by
  ext j
  simp [passiveOrdinaryProjection, coordinateSelector_apply, Pi.add_apply, Pi.smul_apply]

private theorem passivePartC_combo {n q : ℕ} (a b : ℝ) (x y : ComplexSpace (n + q)) :
    passivePartC (a • x + b • y) = a • passivePartC x + b • passivePartC y := by
  ext j
  simp [passivePartC, Pi.add_apply, Pi.smul_apply]

private theorem dist_passiveOrdinaryProjection_le (n q : ℕ) (x y : ComplexSpace (n + q)) :
    dist (passiveOrdinaryProjection (𝕜 := ℂ) n q y)
        (passiveOrdinaryProjection (𝕜 := ℂ) n q x) ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm,
    ← ContinuousLinearMap.map_sub (passiveOrdinaryProjection (𝕜 := ℂ) n q) y x]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  simpa [passiveOrdinaryProjection, coordinateSelector_apply, Pi.sub_apply] using
    norm_le_pi_norm (y - x) (Fin.castAdd q j)

private theorem dist_passivePartC_le (n q : ℕ) (x y : ComplexSpace (n + q)) :
    dist (passivePartC y) (passivePartC x) ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  simpa [passivePartC, Pi.sub_apply] using norm_le_pi_norm (y - x) (Fin.natAdd n j)

private theorem passiveOrdinaryProjection_ofReal_append {n q : ℕ} (b : Space n) (r : Space q) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q (fun j => ((Fin.append b r) j : ℂ)) =
      fun j => (b j : ℂ) := by
  ext j
  simp [passiveOrdinaryProjection, coordinateSelector_apply, Fin.append_left]

private theorem passivePartC_ofReal_append {n q : ℕ} (b : Space n) (r : Space q) :
    passivePartC (fun j => ((Fin.append b r) j : ℂ)) = fun j => (r j : ℂ) := by
  ext j
  simp [passivePartC, Fin.append_right]

private theorem passiveOrdinaryProjection_appendC {n q : ℕ}
    (t : ComplexSpace n) (s : ComplexSpace q) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q (Fin.append t s) = t := by
  ext j
  simp [passiveOrdinaryProjection, coordinateSelector_apply, Fin.append_left]

private theorem passivePartC_append {n q : ℕ} (t : ComplexSpace n) (s : ComplexSpace q) :
    passivePartC (Fin.append t s) = s := by
  ext j
  simp [passivePartC, Fin.append_right]

/-- Sup-norm distance after changing only the passive coordinates. -/
private theorem dist_append_passiveInsert {n q : ℕ} (r : Space q) (t : ComplexSpace n)
    (s : ComplexSpace q) :
    dist (Fin.append t s) (passiveInsertC r t) = dist s (fun j => (r j : ℂ)) := by
  rw [dist_eq_norm, dist_eq_norm]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have h0 : (Fin.append t s - passiveInsertC r t) (Fin.castAdd q i) = 0 := by
        simp [passiveInsertC, Fin.append_left, Pi.sub_apply, sub_self]
      rw [h0, norm_zero]
      exact norm_nonneg _
    · have hco : (Fin.append t s - passiveInsertC r t) (Fin.natAdd n i) =
          (s - fun k => (r k : ℂ)) i := by
        simp [passiveInsertC, Fin.append_right, Pi.sub_apply]
      rw [hco]
      exact norm_le_pi_norm _ i
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have hco : (s - fun k => (r k : ℂ)) i =
        (Fin.append t s - passiveInsertC r t) (Fin.natAdd n i) := by
      simp [passiveInsertC, Fin.append_right, Pi.sub_apply]
    rw [hco]
    exact norm_le_pi_norm _ _

private theorem passiveWorkingSmaller_eq {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) (W : OrdinaryRoom n b) :
    passiveWorkingSmaller r O W =
      O.smaller ∩ (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' W.smaller) ∩
        (passivePartC ⁻¹' ball (fun j => (r j : ℂ)) (O.slack / 8)) := by
  ext x
  simp only [passiveWorkingSmaller, mem_inter_iff, mem_preimage, mem_ball, mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

private theorem passiveWorkingLarger_eq {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) (W : OrdinaryRoom n b) :
    passiveWorkingLarger r O W =
      O.larger ∩ (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' W.larger) ∩
        (passivePartC ⁻¹' ball (fun j => (r j : ℂ)) (O.slack / 2)) := by
  ext x
  simp only [passiveWorkingLarger, mem_inter_iff, mem_preimage, mem_ball, mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

private theorem passiveWorkingSmaller_closure_subset {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) (W : OrdinaryRoom n b) :
    closure (passiveWorkingSmaller r O W) ⊆
      closure O.smaller ∩
        (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' closure W.smaller) ∩
        {x : ComplexSpace (n + q) | dist (passivePartC x) (fun j => (r j : ℂ)) ≤ O.slack / 4} := by
  refine closure_minimal ?_ ?_
  · intro x hx
    simp only [passiveWorkingSmaller, mem_ofPred_eq] at hx
    exact ⟨⟨subset_closure hx.1, subset_closure hx.2.1⟩,
      (le_of_lt hx.2.2).trans (by linarith [O.slack_positive])⟩
  · have hdist : IsClosed {x : ComplexSpace (n + q) |
        dist (passivePartC x) (fun j => (r j : ℂ)) ≤ O.slack / 4} := by
      have hEq : {x : ComplexSpace (n + q) |
          dist (passivePartC x) (fun j => (r j : ℂ)) ≤ O.slack / 4} =
          passivePartC ⁻¹' closedBall (fun j => (r j : ℂ)) (O.slack / 4) := by
        ext x
        simp only [mem_ofPred_eq, mem_preimage, mem_closedBall]
      rw [hEq]
      exact isClosed_closedBall.preimage (passivePartC_continuous n q)
    exact (isClosed_closure.inter
      (isClosed_closure.preimage (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous)).inter hdist

/-- The working room cut from a new room, an old room and a passive
eighth-slack ball is an ordinary room with slack `min W.slack (O.slack / 4)`
(its closure lies in the closure of `O.smaller`; a ball of that radius around a
closure point stays in `O.larger`, projects into `W.larger`, and keeps passive
coordinates within half the slack); an old point of `W.larger ⊆
passivePushLarger r O` with passive values within half the slack lies in the
working larger set (use `passiveRoomFacts`, second conjunct).
Source: 04-calculus.tex:46–77,1089–1144. -/
theorem passiveWorkingRoomFacts {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) : PassiveWorkingRoomFacts r O := by
  constructor
  · intro W
    have hquarter : O.slack / 4 < O.slack / 2 :=
      (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 2)).2
        (mul_lt_mul_of_pos_left (by norm_num : (2 : ℝ) < 4) O.slack_positive)
    have hslack_le : min W.slack (O.slack / 4) ≤ O.slack :=
      (min_le_right _ _).trans
        (div_le_self (le_of_lt O.slack_positive) (by norm_num : (1 : ℝ) ≤ 4))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [passiveWorkingSmaller_eq r O W]
      exact ((O.smaller_open.inter ((W.smaller_open).preimage
        (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous)).inter
        ((isOpen_ball (x := fun j => (r j : ℂ)) (ε := O.slack / 8)).preimage
          (passivePartC_continuous n q)))
    · rw [passiveWorkingLarger_eq r O W]
      exact ((O.larger_open.inter ((W.larger_open).preimage
        (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous)).inter
        ((isOpen_ball (x := fun j => (r j : ℂ)) (ε := O.slack / 2)).preimage
          (passivePartC_continuous n q)))
    · intro x hx y hy a b ha hb hab
      refine ⟨O.smaller_convex hx.1 hy.1 ha hb hab, ?_, ?_⟩
      · rw [passiveOrdinaryProjection_combo a b x y]
        exact W.smaller_convex hx.2.1 hy.2.1 ha hb hab
      · rw [passivePartC_combo a b x y, ← mem_ball]
        exact convex_ball _ _ (mem_ball.mpr hx.2.2) (mem_ball.mpr hy.2.2) ha hb hab
    · intro x hx y hy a b ha hb hab
      refine ⟨O.larger_convex hx.1 hy.1 ha hb hab, ?_, ?_⟩
      · rw [passiveOrdinaryProjection_combo a b x y]
        exact W.larger_convex hx.2.1 hy.2.1 ha hb hab
      · rw [passivePartC_combo a b x y, ← mem_ball]
        exact convex_ball _ _ (mem_ball.mpr hx.2.2) (mem_ball.mpr hy.2.2) ha hb hab
    · refine ⟨O.contains_germ, ?_, ?_⟩
      · rw [passiveOrdinaryProjection_ofReal_append]
        exact W.contains_germ
      · rw [passivePartC_ofReal_append, dist_self]
        exact div_pos O.slack_positive (by norm_num : (0 : ℝ) < 8)
    · exact O.compact_closure.of_isClosed_subset isClosed_closure
        (closure_mono fun x hx => hx.1)
    · intro x hx
      obtain ⟨⟨hxO, hxW⟩, hxdist⟩ := passiveWorkingSmaller_closure_subset r O W hx
      exact ⟨O.closure_inside hxO, W.closure_inside hxW, lt_of_le_of_lt hxdist hquarter⟩
    · exact lt_min W.slack_positive (div_pos O.slack_positive (by norm_num : (0 : ℝ) < 4))
    · intro x hx y hy
      obtain ⟨⟨hxO, hxW⟩, hxdist⟩ := passiveWorkingSmaller_closure_subset r O W hx
      refine ⟨?_, ?_, ?_⟩
      · exact O.slack_ball x hxO (ball_subset_ball hslack_le hy)
      · have hmem : passiveOrdinaryProjection (𝕜 := ℂ) n q y ∈
            ball (passiveOrdinaryProjection (𝕜 := ℂ) n q x) W.slack := by
          rw [mem_ball] at hy ⊢
          exact ((dist_passiveOrdinaryProjection_le n q x y).trans_lt hy).trans_le
            (min_le_left _ _)
        exact W.slack_ball _ hxW hmem
      · have h1 : dist (passivePartC y) (fun j => (r j : ℂ)) ≤
            dist (passivePartC y) (passivePartC x) +
              dist (passivePartC x) (fun j => (r j : ℂ)) :=
          dist_triangle _ _ _
        have h2 : dist (passivePartC y) (passivePartC x) +
            dist (passivePartC x) (fun j => (r j : ℂ)) ≤ dist y x + O.slack / 4 :=
          add_le_add (dist_passivePartC_le n q x y) hxdist
        have h3 : dist y x + O.slack / 4 < min W.slack (O.slack / 4) + O.slack / 4 := by
          rw [mem_ball] at hy
          exact add_lt_add_left hy _
        have h4 : min W.slack (O.slack / 4) + O.slack / 4 ≤ O.slack / 4 + O.slack / 4 :=
          add_le_add_left (min_le_right _ _) _
        have h5 : O.slack / 4 + O.slack / 4 = O.slack / 2 := by ring
        exact (h1.trans h2).trans_lt (h3.trans_le (h4.trans (le_of_eq h5)))
    · exact O.larger_compact_closure.of_isClosed_subset isClosed_closure
        (closure_mono fun x hx => hx.1)
  · intro W hWL t ht s hs
    have htL : t ∈ passivePushLarger r O := hWL ht
    obtain ⟨x, hx, hdx⟩ := htL
    have hnear : dist (Fin.append t s) x < O.slack := by
      have hsum : dist (Fin.append t s) (passiveInsertC r t) + dist (passiveInsertC r t) x <
          O.slack / 2 + O.slack / 2 := by
        rw [dist_append_passiveInsert]
        exact add_lt_add hs hdx
      have heq : O.slack / 2 + O.slack / 2 = O.slack := by ring
      exact (dist_triangle (Fin.append t s) (passiveInsertC r t) x).trans_lt
        (lt_of_lt_of_eq hsum heq)
    refine ⟨O.slack_ball x hx (mem_ball.mpr hnear), ?_, ?_⟩
    · rw [passiveOrdinaryProjection_appendC]
      exact ht
    · rw [passivePartC_append]
      exact hs

end Hilbert16.OrdinaryPacketPackages
