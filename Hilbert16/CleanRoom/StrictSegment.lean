import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.TrackGrowth
import Mathlib.Analysis.Calculus.Deriv.Pi
/-! # Small derivatives between two nearby readings of a strict operand

At common free inputs the ordinary segment lies in the same regime.
Every coordinate derivative of a strict operand tends to zero there.
Combining these finitely many bounds gives any prescribed Lipschitz
constant on the segment.
Source: `05-elimination.tex:120–135,283–302,383–400,495–506`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T Tag : Type} {m k n M K N d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space N}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} {x y : ℕ → Space (N + K)} {s : ℕ → ℕ}

theorem Tracks.segment_near (tr : Tracks B.point c x s)
    (inside : ∀ᶠ i in atTop, x i ∈ (Y 0).core.realDomain)
    (free : ∀ᶠ i in atTop, y i ∈ frozenSlice id x i)
    (near : Tendsto (fun i => y i - x i) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ z ∈ segment ℝ (x i) (y i), z ∈ (Y 0).core.realDomain ∧
      (∀ j, dist (z (Fin.castAdd K j)) (c j) < r) ∧
      ∀ j, |z (Fin.natAdd N j) - B.point (s i) (Fin.natAdd N j)| ≤ 1 := by
  obtain ⟨δ, hδ, sub⟩ := Metric.isOpen_iff.mp
    (Y 0).core.ordinaryDomain_open c (Y 0).core.ordinary_contains
  have pos := lt_min hr hδ
  filter_upwards [inside, free, tr.near pos, tr.2.2 1 one_pos,
    Metric.tendsto_nhds.mp near _ (half_pos pos)] with i hi hf ht hb hd z hz
  rw [dist_zero_right, ← dist_eq_norm] at hd
  have close : dist z (x i) < min r δ / 2 := by
    have le := Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ hz)
    exact le.trans_lt (by rwa [dist_comm])
  have ord := (ht z close).1
  have same := (frozenSlice_convex id x i).segment_subset (frozenSlice_anchor _ _ i) hf hz
  refine ⟨((Y 0).core.real_domain_product _).mpr ⟨sub ?_, ?_⟩,
    fun j => (ord j).trans_le (min_le_left _ _), fun j => ?_⟩
  · exact mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun j => (ord j).trans_le (min_le_right _ _))
  · have eq : (fun j => z (Fin.natAdd N j)) = fun j => x i (Fin.natAdd N j) := funext same
    rw [eq]
    exact (((Y 0).core.real_domain_product _).mp hi).2
  · rw [show z (Fin.natAdd N j) = x i (Fin.natAdd N j) from same j]
    exact (hb j).le

end Hilbert16.CleanRoom
