import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.BackgroundTest
import Hilbert16.CleanRoom.TrackedRegime
/-! # Background jets near a regime of independent real points

Any failure of a fixed-order bound gives points approaching the
anchors with unbounded jets. Their free coordinates differ by
vanishing amounts, so a subsequence supplies another regime of
the same core, to which the first-band test applies.
Source: `02-flags.tex:192–259`, `04-calculus.tex:141–158,197–205,
223–231,704–794`, `05-elimination.tex:120–131`. -/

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

end Hilbert16.CleanRoom.Background
