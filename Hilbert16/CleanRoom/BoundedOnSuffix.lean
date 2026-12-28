import Hilbert16.Blueprint.Elimination.Normalization.OrdinaryInputAppendFreeInput
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.TrackedRegime
/-! # An ordinary bound from continuations of a given history

A sequence violating the bound gives a selection of anchors
with vanishing ordinary adjustments and unchanged free inputs.
The resulting continuation retains every previous input map,
so a bound on continuations applies at these same points.
Source: `04-calculus.tex:197–205,561–586,607–615,1107–1137`,
`05-elimination.tex:43–48,283–306,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (E : Endpoint source)

def Earlier.fixedFree {E Z : Endpoint source} (tail : E.Earlier Z) : Prop :=
  ∀ i, E.field.freeInput (E.inputAt Z tail (Z.anchors.point i)) =
    E.field.freeInput (E.anchors.point (E.indexAt Z tail i))

theorem ordinary_of_suffix (test : Space (E.n + E.k) → Prop)
    (bound : ∀ (Z : Endpoint source) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ i in atTop, test (E.inputAt Z tail (Z.anchors.point i))) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ x, dist (E.field.ordinaryInput x) E.b < r →
      E.field.freeInput x = E.field.freeInput (E.anchors.point i) → test x := by
  obtain ⟨r, hr, room⟩ := Metric.isOpen_iff.mp E.field.core.ordinaryDomain_open
    E.b E.field.core.ordinary_contains
  by_contra absent
  let δ (a : ℕ) := min r (1 / ((a : ℝ) + 1))
  have bad (a : ℕ) : ∃ q ≥ a, ∃ t ∈ ball E.b (δ a),
      ¬ test (Fin.append t (fun j => E.anchors.point q (Fin.natAdd E.n j))) := by
    by_contra none
    apply absent
    refine ⟨δ a, lt_min hr (by positivity), ?_⟩
    filter_upwards [eventually_ge_atTop a] with q hq x hx fixed
    by_contra miss
    refine none ⟨q, hq, E.field.ordinaryInput x, hx, ?_⟩
    change ¬ test (Fin.append (E.field.ordinaryInput x) (E.field.freeInput (E.anchors.point q)))
    rw [← fixed, RealPacketField.ordinaryInput_append_freeInput]
    exact miss
  choose q hq t ht miss using bad
  have large := tendsto_atTop_mono hq tendsto_id
  obtain ⟨v, hv, strict⟩ := strictMono_subseq_of_tendsto_atTop large
  let H := E.history.subsequence (q ∘ v) strict
  let x (i : ℕ) := Fin.append (t (v i)) (fun j => E.anchors.point (q (v i)) (Fin.natAdd E.n j))
  have ord : Tendsto t atTop (𝓝 E.b) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun a => (mem_ball.mp (ht a)).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have free (i : ℕ) (j : Fin E.k) :
      x i (Fin.natAdd E.n j) = (reindex E.anchors (q ∘ v) strict).point i (Fin.natAdd E.n j) :=
    Fin.append_right _ _ _
  have track : Tracks (reindex E.anchors (q ∘ v) strict).point E.b x id := by
    refine ⟨tendsto_id, ?_, ?_⟩
    · simpa only [x, Fin.append_left, Function.comp_def] using ord.comp hv.tendsto_atTop
    · intro ε hε
      exact Eventually.of_forall fun i j => by rw [id_eq, free, sub_self, abs_zero]; exact hε
  have inside (i) : x i ∈ E.field.core.realDomain := by
    apply (E.field.core.real_domain_product _).mpr
    simp only [x, Fin.append_left, Fin.append_right]
    exact ⟨room (Metric.ball_subset_ball (min_le_left _ _) (ht _)),
      ((E.field.core.real_domain_product _).mp (E.anchors.admissible _)).2⟩
  obtain ⟨s, B', H', S, _, points, _, _, idx, input⟩ := H.select_adjustment track
    (Eventually.of_forall inside) (Eventually.of_forall fun i j => free i (H.oldFree j))
  have first := E.history.subsequence_earlier (q ∘ v) strict
  have fixed : (first.trans S.earlier).fixedFree := by
    intro i
    change E.field.freeInput (E.history.endpoint.inputAt H'.endpoint (first.trans S.earlier)
      (B'.point i)) = E.field.freeInput (E.anchors.point
        (E.history.endpoint.indexAt H'.endpoint (first.trans S.earlier) i))
    rw [inputAt_trans first S.earlier, indexAt_trans first S.earlier,
      E.history.subsequence_inputAt (q ∘ v) strict first, E.history.subsequence_indexAt (q ∘ v) strict first,
      input, idx, points]
    exact funext (free (s i))
  obtain ⟨i, hi⟩ := (bound H'.endpoint (first.trans S.earlier) fixed).exists
  change test (E.history.endpoint.inputAt H'.endpoint (first.trans S.earlier) (B'.point i)) at hi
  rw [inputAt_trans first S.earlier, E.history.subsequence_inputAt (q ∘ v) strict first, input] at hi
  change test (B'.point i) at hi
  rw [points] at hi
  exact miss (v (s i)) hi

#print axioms ordinary_of_suffix

theorem bounded_of_suffix (g : Space (E.n + E.k) → ℝ)
    (bound : ∀ (Z : Endpoint source) (tail : E.Earlier Z),
      ∀ᶠ i in atTop, |g (E.inputAt Z tail (Z.anchors.point i))| ≤ 1) :
    PacketFormula.BoundedNear E.anchors.point E.b g := by
  obtain ⟨r, hr, ev⟩ := E.ordinary_of_suffix (fun y => |g y| ≤ 1) (fun Z tail _ => bound Z tail)
  refine ⟨r, 1, hr, one_pos, ?_⟩
  filter_upwards [ev] with i hi t ht
  apply hi
  · have eq : E.field.ordinaryInput (Fin.append t (E.field.freeInput (E.anchors.point i))) = t :=
      funext fun _ => Fin.append_left _ _ _
    exact eq.symm ▸ mem_ball.mp ht
  · exact funext fun _ => Fin.append_right _ _ _

#print axioms bounded_of_suffix

end Hilbert16.CleanRoom.Endpoint
