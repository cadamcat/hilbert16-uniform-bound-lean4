import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set
open scoped Topology

private theorem passiveOrdinaryProjection_ofReal_append {n q : ℕ} (b : Space n) (r : Space q) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q (fun j => ((Fin.append b r) j : ℂ)) =
      fun j => (b j : ℂ) := by
  ext j
  simp [passiveOrdinaryProjection, coordinateSelector_apply, Fin.append_left]

private theorem passiveOrdinaryProjection_appendC {n q : ℕ}
    (t : ComplexSpace n) (s : ComplexSpace q) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q (Fin.append t s) = t := by
  ext j
  simp [passiveOrdinaryProjection, coordinateSelector_apply, Fin.append_left]

private theorem append_passiveOrdinaryProjection_passivePartC {n q : ℕ}
    (x : ComplexSpace (n + q)) :
    Fin.append (passiveOrdinaryProjection (𝕜 := ℂ) n q x) (passivePartC x) = x := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [passiveOrdinaryProjection, coordinateSelector_apply, Fin.append_left]
  · intro j
    simp [passivePartC, Fin.append_right]

private theorem dist_append_same_right {n q : ℕ}
    (t t' : ComplexSpace n) (s : ComplexSpace q) :
    dist (Fin.append t s) (Fin.append t' s) ≤ dist t t' := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (t - t'))]
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [Fin.append_left, dist_eq_norm] using (norm_le_pi_norm (t - t') j)
  · intro j
    simp [Fin.append_right]

private theorem passiveOrdinaryProjection_combo {n q : ℕ} (a b : ℝ)
    (x y : ComplexSpace (n + q)) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q (a • x + b • y) =
      a • passiveOrdinaryProjection (𝕜 := ℂ) n q x +
        b • passiveOrdinaryProjection (𝕜 := ℂ) n q y := by
  ext j
  simp [passiveOrdinaryProjection, coordinateSelector_apply, Pi.add_apply, Pi.smul_apply]

private theorem convex_image_passiveOrdinaryProjection {n q : ℕ}
    {S : Set (ComplexSpace (n + q))} (hS : Convex ℝ S) :
    Convex ℝ (passiveOrdinaryProjection (𝕜 := ℂ) n q '' S) := by
  intro y1 hy1 y2 hy2 a b ha hb hab
  rcases hy1 with ⟨x1, hx1, rfl⟩
  rcases hy2 with ⟨x2, hx2, rfl⟩
  refine ⟨a • x1 + b • x2, hS hx1 hx2 ha hb hab, ?_⟩
  rw [passiveOrdinaryProjection_combo]

private theorem isOpen_image_passiveOrdinaryProjection {n q : ℕ}
    {U : Set (ComplexSpace (n + q))} (hU : IsOpen U) :
    IsOpen (passiveOrdinaryProjection (𝕜 := ℂ) n q '' U) := by
  rw [Metric.isOpen_iff]
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  rw [Metric.isOpen_iff] at hU
  rcases hU x hx with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, ?_⟩
  intro y' hy'
  have hdec : Fin.append (passiveOrdinaryProjection (𝕜 := ℂ) n q x) (passivePartC x) = x :=
    append_passiveOrdinaryProjection_passivePartC x
  have hdist : dist (Fin.append y' (passivePartC x)) x ≤
      dist y' (passiveOrdinaryProjection (𝕜 := ℂ) n q x) := by
    have hle := dist_append_same_right y' (passiveOrdinaryProjection (𝕜 := ℂ) n q x) (passivePartC x)
    rwa [hdec] at hle
  have hmem : Fin.append y' (passivePartC x) ∈ Metric.ball x ε := by
    rw [Metric.mem_ball] at hy' ⊢
    exact lt_of_le_of_lt hdist hy'
  exact ⟨Fin.append y' (passivePartC x), hball hmem, passiveOrdinaryProjection_appendC y' (passivePartC x)⟩

/-- Coordinate projection of a nested convex ordinary room retains the
same slack between its two projected sets.
Source: 04-calculus.tex:46–77,1089–1144. -/
/- Ordinary projection is a continuous open linear map with the coordinate
insertion as a norm-nonincreasing right inverse. Images retain convexity
and the germ. Compactness of the smaller closure gives representatives
for its projected closure. Lift each slack-ball displacement while keeping
the passive coordinates to obtain the same slack in the projected room. -/
theorem passiveProjectedRoom_facts
    {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    RoomFacts b
      (passiveOrdinaryProjection (𝕜 := ℂ) n q '' O.smaller)
      (passiveOrdinaryProjection (𝕜 := ℂ) n q '' O.larger) O.slack := by
  let π := passiveOrdinaryProjection (𝕜 := ℂ) n q
  have hcompact : IsCompact (π '' closure O.smaller) :=
    O.compact_closure.image π.continuous
  have hclosed : IsClosed (π '' closure O.smaller) :=
    hcompact.isClosed
  have hsub : closure (π '' O.smaller) ⊆ π '' closure O.smaller :=
    closure_minimal (image_mono subset_closure) hclosed
  have hcompactL : IsCompact (π '' closure O.larger) :=
    O.larger_compact_closure.image π.continuous
  have hclosedL : IsClosed (π '' closure O.larger) :=
    hcompactL.isClosed
  have hsubL : closure (π '' O.larger) ⊆ π '' closure O.larger :=
    closure_minimal (image_mono subset_closure) hclosedL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_image_passiveOrdinaryProjection O.smaller_open
  · exact isOpen_image_passiveOrdinaryProjection O.larger_open
  · exact convex_image_passiveOrdinaryProjection O.smaller_convex
  · exact convex_image_passiveOrdinaryProjection O.larger_convex
  · refine ⟨fun j => ((Fin.append b r) j : ℂ), O.contains_germ, ?_⟩
    exact passiveOrdinaryProjection_ofReal_append b r
  · exact hcompact.of_isClosed_subset isClosed_closure hsub
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hsub hy
    exact ⟨x, O.closure_inside hx, rfl⟩
  · exact O.slack_positive
  · intro y hy y' hy'
    obtain ⟨x, hx, rfl⟩ := hsub hy
    have hdec : Fin.append (π x) (passivePartC x) = x :=
      append_passiveOrdinaryProjection_passivePartC x
    have hdist : dist (Fin.append y' (passivePartC x)) x ≤ dist y' (π x) := by
      have hle := dist_append_same_right y' (π x) (passivePartC x)
      rwa [hdec] at hle
    have hball : Fin.append y' (passivePartC x) ∈ Metric.ball x O.slack := by
      rw [Metric.mem_ball] at hy' ⊢
      exact lt_of_le_of_lt hdist hy'
    refine ⟨Fin.append y' (passivePartC x), O.slack_ball x hx hball, ?_⟩
    exact passiveOrdinaryProjection_appendC y' (passivePartC x)
  · exact hcompactL.of_isClosed_subset isClosed_closure hsubL

end Hilbert16.OrdinaryPacketPackages
