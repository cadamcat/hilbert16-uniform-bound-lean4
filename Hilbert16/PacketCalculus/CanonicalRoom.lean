import Mathlib.Topology.MetricSpace.ProperSpace
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# A canonical ordinary room inside an open set

The balls around the ordinary germ point of the largest admissible radius
(capped at one) give an ordinary room inside any open set containing the
point. The construction is monotone: a smaller open set gives a smaller room,
so finite request preparations built from it commute with later extensions.
Source: 04-calculus.tex:46–77.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Metric

variable {n : ℕ} {b : Space n}

/-- Radii of balls about the germ point inside `S`, at most one. -/
def admissibleRadii (b : Space n) (S : Set (ComplexSpace n)) : Set ℝ :=
  {r | 0 < r ∧ r ≤ 1 ∧ ball (fun j => (b j : ℂ)) r ⊆ S}

/-- The canonical radius: the supremum of the admissible radii. -/
def canonicalRadius (b : Space n) (S : Set (ComplexSpace n)) : ℝ :=
  sSup (admissibleRadii b S)

theorem admissibleRadii_nonempty {S : Set (ComplexSpace n)} (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) : (admissibleRadii b S).Nonempty := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS _ hb
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, ?_⟩
  exact (ball_subset_ball (min_le_left _ _)).trans hball

theorem admissibleRadii_bddAbove (S : Set (ComplexSpace n)) :
    BddAbove (admissibleRadii b S) :=
  ⟨1, fun _ hr => hr.2.1⟩

theorem canonicalRadius_pos {S : Set (ComplexSpace n)} (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) : 0 < canonicalRadius b S := by
  obtain ⟨r, hr⟩ := admissibleRadii_nonempty hS hb
  exact lt_of_lt_of_le hr.1 (le_csSup (admissibleRadii_bddAbove S) hr)

theorem ball_half_canonicalRadius_subset {S : Set (ComplexSpace n)} (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) :
    ball (fun j => (b j : ℂ)) (canonicalRadius b S / 2) ⊆ S := by
  have hpos := canonicalRadius_pos hS hb
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup (admissibleRadii_nonempty hS hb)
    (show canonicalRadius b S / 2 < canonicalRadius b S by linarith)
  exact (ball_subset_ball hlt.le).trans hr.2.2

theorem canonicalRadius_mono {S S' : Set (ComplexSpace n)} (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) (hSS' : S ⊆ S') :
    canonicalRadius b S ≤ canonicalRadius b S' :=
  csSup_le_csSup (admissibleRadii_bddAbove S') (admissibleRadii_nonempty hS hb)
    fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.trans hSS'⟩

/-- The canonical room: balls of a quarter and a half of the canonical radius. -/
def canonicalRoom (S : Set (ComplexSpace n)) (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) : OrdinaryRoom n b :=
  let p : ComplexSpace n := fun j => (b j : ℂ)
  let r := canonicalRadius b S / 4
  have hr : 0 < r := by have := canonicalRadius_pos hS hb; dsimp [r]; positivity
  have hclosed : ∀ x ∈ closure (ball p r), dist x p ≤ r := fun x hx =>
    Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
  { smaller := ball p r
    larger := ball p (2 * r)
    smaller_open := isOpen_ball
    larger_open := isOpen_ball
    smaller_convex := convex_ball _ _
    larger_convex := convex_ball _ _
    contains_germ := mem_ball_self hr
    compact_closure := (isCompact_closedBall p r).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
    larger_compact_closure := by
      apply (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      exact Metric.closure_ball_subset_closedBall
    closure_inside := fun x hx => mem_ball.mpr (by have h := hclosed x hx; linarith)
    slack := r / 2
    slack_positive := by positivity
    slack_ball := by
      intro x hx z hz
      apply mem_ball.mpr
      have hx' := hclosed x hx
      have hz' := mem_ball.mp hz
      have htriangle := dist_triangle z x p
      linarith }

theorem canonicalRoom_smaller (S : Set (ComplexSpace n)) (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) :
    (canonicalRoom S hS hb).smaller = ball (fun j => (b j : ℂ)) (canonicalRadius b S / 4) := rfl

theorem canonicalRoom_larger (S : Set (ComplexSpace n)) (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) :
    (canonicalRoom S hS hb).larger =
      ball (fun j => (b j : ℂ)) (2 * (canonicalRadius b S / 4)) := rfl

theorem canonicalRoom_larger_subset (S : Set (ComplexSpace n)) (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) : (canonicalRoom S hS hb).larger ⊆ S := by
  rw [canonicalRoom_larger]
  refine (ball_subset_ball ?_).trans (ball_half_canonicalRadius_subset hS hb)
  linarith

/-- The larger canonical room lies in a compact subset of `S`: the closed ball
of radius half the canonical radius. -/
theorem canonicalRoom_larger_subset_compact (S : Set (ComplexSpace n)) (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) :
    ∃ K : Set (ComplexSpace n), IsCompact K ∧ K ⊆ S ∧ (canonicalRoom S hS hb).larger ⊆ K := by
  have hpos := canonicalRadius_pos hS hb
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup (admissibleRadii_nonempty hS hb)
    (show canonicalRadius b S * (3 / 4) < canonicalRadius b S by linarith)
  refine ⟨Metric.closedBall (fun j => (b j : ℂ)) (canonicalRadius b S / 2),
    isCompact_closedBall _ _, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (by linarith)).trans hr.2.2
  · rw [canonicalRoom_larger]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))

theorem canonicalRoom_smaller_mono {S S' : Set (ComplexSpace n)} (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) (hS' : IsOpen S') (hb' : (fun j => (b j : ℂ)) ∈ S')
    (hSS' : S ⊆ S') : (canonicalRoom S hS hb).smaller ⊆ (canonicalRoom S' hS' hb').smaller := by
  rw [canonicalRoom_smaller, canonicalRoom_smaller]
  exact ball_subset_ball (by linarith [canonicalRadius_mono hS hb hSS'])

theorem canonicalRoom_larger_mono {S S' : Set (ComplexSpace n)} (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) (hS' : IsOpen S') (hb' : (fun j => (b j : ℂ)) ∈ S')
    (hSS' : S ⊆ S') : (canonicalRoom S hS hb).larger ⊆ (canonicalRoom S' hS' hb').larger := by
  rw [canonicalRoom_larger, canonicalRoom_larger]
  exact ball_subset_ball (by linarith [canonicalRadius_mono hS hb hSS'])

theorem canonicalRoom_larger_bounded (S : Set (ComplexSpace n)) (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) :
    ∀ z ∈ (canonicalRoom S hS hb).larger, ‖z‖ ≤ ‖(fun j => (b j : ℂ))‖ + 1 := by
  intro z hz
  rw [canonicalRoom_larger] at hz
  have hd : ‖z - (fun j => (b j : ℂ))‖ < 2 * (canonicalRadius b S / 4) := by
    simpa only [mem_ball, dist_eq_norm] using hz
  have hle : canonicalRadius b S ≤ 1 :=
    csSup_le (admissibleRadii_nonempty hS hb) fun _ hr => hr.2.1
  calc
    ‖z‖ = ‖(z - (fun j => (b j : ℂ))) + (fun j => (b j : ℂ))‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - (fun j => (b j : ℂ))‖ + ‖(fun j => (b j : ℂ))‖ := norm_add_le _ _
    _ ≤ _ := by linarith

#print axioms canonicalRoom_larger_mono

/-- The radius kept for an open set about the germ point: an eighth of its canonical radius. It
reads only the set, never a room. -/
def keptRadius (b : Space n) (S : Set (ComplexSpace n)) : ℝ :=
  canonicalRadius b S / 8

/-- The ball of the kept radius about the germ point. -/
def keptBall (b : Space n) (S : Set (ComplexSpace n)) : Set (ComplexSpace n) :=
  ball (fun j => (b j : ℂ)) (keptRadius b S)

theorem keptRadius_pos {S : Set (ComplexSpace n)} (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) : 0 < keptRadius b S := by
  have h := canonicalRadius_pos hS hb
  unfold keptRadius
  linarith

/-- The closed ball of twice the kept radius lies in the set. -/
theorem closedBall_two_keptRadius_subset {S : Set (ComplexSpace n)} (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) :
    closedBall (fun j => (b j : ℂ)) (2 * keptRadius b S) ⊆ S := by
  have h := canonicalRadius_pos hS hb
  refine (closedBall_subset_ball ?_).trans (ball_half_canonicalRadius_subset hS hb)
  unfold keptRadius
  linarith

theorem keptBall_open (b : Space n) (S : Set (ComplexSpace n)) : IsOpen (keptBall b S) :=
  isOpen_ball

theorem keptBall_subset {S : Set (ComplexSpace n)} (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) : keptBall b S ⊆ S := by
  have h := keptRadius_pos hS hb
  exact ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans (closedBall_two_keptRadius_subset hS hb))

/-- An ordinary room cut by the ball of radius `ρ` about the germ point (smaller room) and the
ball of radius `2ρ` (larger room). The radius is chosen before the room and does not read it. -/
def ballCutRoom (O : OrdinaryRoom n b) (ρ : ℝ) (hρ : 0 < ρ) : OrdinaryRoom n b where
  smaller := O.smaller ∩ ball (fun j => (b j : ℂ)) ρ
  larger := O.larger ∩ ball (fun j => (b j : ℂ)) (2 * ρ)
  smaller_open := O.smaller_open.inter isOpen_ball
  larger_open := O.larger_open.inter isOpen_ball
  smaller_convex := O.smaller_convex.inter (convex_ball _ _)
  larger_convex := O.larger_convex.inter (convex_ball _ _)
  contains_germ := ⟨O.contains_germ, mem_ball_self hρ⟩
  compact_closure := O.compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_left)
  larger_compact_closure := O.larger_compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_left)
  closure_inside := by
    intro x hx
    have h1 : x ∈ closure O.smaller := closure_mono inter_subset_left hx
    have h2 : x ∈ closedBall (fun j => (b j : ℂ)) ρ :=
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hx
    refine ⟨O.closure_inside h1, ?_⟩
    rw [mem_closedBall] at h2
    rw [mem_ball]
    linarith
  slack := min O.slack ρ
  slack_positive := lt_min O.slack_positive hρ
  slack_ball := by
    intro x hx y hy
    have h1 : x ∈ closure O.smaller := closure_mono inter_subset_left hx
    have h2 : x ∈ closedBall (fun j => (b j : ℂ)) ρ :=
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hx
    refine ⟨O.slack_ball x h1 (ball_subset_ball (min_le_left _ _) hy), ?_⟩
    rw [mem_closedBall] at h2
    rw [mem_ball] at hy ⊢
    calc dist y (fun j => (b j : ℂ)) ≤ dist y x + dist x (fun j => (b j : ℂ)) :=
          dist_triangle _ _ _
      _ < min O.slack ρ + ρ := by linarith
      _ ≤ 2 * ρ := by linarith [min_le_right O.slack ρ]

end Hilbert16.PacketCalculus
