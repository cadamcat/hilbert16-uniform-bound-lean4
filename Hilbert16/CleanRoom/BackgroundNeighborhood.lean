import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BackgroundTest
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.LocalElimination.TestLaws
/-! # Background jets near a regime of independent real points

Any failure of a fixed-order bound gives points approaching the
anchors with unbounded jets. Their free coordinates differ by
vanishing amounts, so a subsequence supplies another regime of
the same core, to which the first-band test applies.
Source: `02-flags.tex:192–259`, `04-calculus.tex:141–158,197–205,
223–231,704–794`, `05-elimination.tex:120–131`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Background

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem neighborhood (law : ComplexDatumLaw C) (B : PacketRegimeWitness C) (order : ℕ) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ q in atTop, ∀ x ∈ C.realDomain, dist x (B.point q) < r →
      ∀ i, ‖iteratedFDeriv ℝ order (fun y => C.realBackgroundFunction y i) x‖ ≤ K := by
  by_contra absent
  have bad (p : ℕ) : ∃ᶠ q in atTop, ∃ x ∈ C.realDomain,
      dist x (B.point q) < 1 / ((p : ℝ) + 1) ∧
        ∃ i, (p : ℝ) + 1 < ‖iteratedFDeriv ℝ order (fun y => C.realBackgroundFunction y i) x‖ := by
    by_contra no
    apply absent
    refine ⟨1 / ((p : ℝ) + 1),(p : ℝ) + 1,by positivity,by positivity,?_⟩
    rw [Filter.not_frequently] at no
    filter_upwards [no] with q h x hx d i
    exact le_of_not_gt fun large => h ⟨x,hx,d,i,large⟩
  obtain ⟨s,hs,chosen⟩ := Filter.extraction_forall_of_frequently bad
  choose x inside near i large using chosen
  have small : Tendsto (fun q => x q - B.point (s q)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun q => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← dist_eq_norm]
    exact (near q).le
  have track : Tracks (reindex B s hs).point b x id :=
    Tracks.of_sub (reindex B s hs).ordinary_converges small
  obtain ⟨t,ht,⟨B',eq⟩,_⟩ := track.select_regime (Eventually.of_forall inside)
    (Eventually.of_forall (fun _ => True.intro))
  obtain ⟨v,hv,M,bound⟩ := subsequence_bound law B' order
  obtain ⟨q,hq,size⟩ := (bound.and ((ht.comp hv).tendsto_atTop.eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)))).exists
  rw [eq,Function.comp_apply] at hq
  exact (large (t (v q))).not_ge ((hq _).trans (size.trans (le_add_of_nonneg_right one_pos.le)))

/-- The ordinary radius is common along the tail. Only the free
radius uses the openness at each individual point. -/
theorem near_jets (P : RealPacketField Tag F n b) (law : ComplexDatumLaw P.core)
    (B : PacketRegimeWitness P.core) : NearBackgroundJets P B.point := by
  intro order
  obtain ⟨r,K,pos,hK,bound⟩ := neighborhood law B order
  obtain ⟨s,hs,room⟩ := Metric.mem_nhds_iff.mp
    (P.core.ordinaryDomain_open.mem_nhds P.core.ordinary_contains)
  have free (q : ℕ) : P.freeInput (B.point q) ∈ P.core.freeDomain :=
    ((P.core.real_domain_product _).mp (B.admissible q)).2
  choose δ positive cover using fun q =>
    Metric.mem_nhds_iff.mp (P.core.freeDomain_open.mem_nhds (free q))
  refine ⟨min r (s/2),K,δ,lt_min pos (half_pos hs),hK,positive,?_⟩
  filter_upwards [bound,B.ordinary_converges.eventually (ball_mem_nhds b (half_pos hs))]
    with q hq hnear x near fixed
  have ordinary : dist (P.ordinaryInput x) (P.ordinaryInput (B.point q)) < s / 2 :=
    lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr fun j =>
      dist_le_pi_dist x (B.point q) (Fin.castAdd k j)) (near.trans_le (min_le_right _ _))
  have mem : x ∈ P.core.realDomain := by
    refine (P.core.real_domain_product x).mpr ⟨room ?_,cover q (mem_ball.mpr fixed)⟩
    exact mem_ball.mpr ((dist_triangle (P.ordinaryInput x) (P.ordinaryInput (B.point q)) b).trans_lt
      ((add_lt_add ordinary (mem_ball.mp hnear)).trans_eq (add_halves s)))
  exact ⟨mem,fun i _ => hq x mem (near.trans_le (min_le_left _ _)) i⟩

#print axioms neighborhood
#print axioms near_jets

end Hilbert16.CleanRoom.Background
