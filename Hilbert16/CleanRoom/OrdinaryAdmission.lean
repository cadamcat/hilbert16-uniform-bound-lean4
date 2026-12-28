import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The real bound before a new analytic evaluation

Compare with a positive old expression at the projection of
each selection of ordinary points. The errors tend to zero in
the current width at those points. This preserves the ordinary
limit and supplies a real bound on a fixed neighborhood.
Source: `04-calculus.tex:197–209,561–586,607–615`,
`05-elimination.tex:319–328,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {s time : ℕ → ℕ} {h : I.Earlier E} {p : CommonInputs U E R.mode.fresh}
  {u : Space (U.n + U.k) → ℝ} {v : Space (E.n + E.k) → ℝ}

theorem OrdinaryComparison.limit_on_ordinary (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (one : 1 ≤ accuracy)
    (near : R.OrdinaryComparison p accuracy u v) (tail : E.Earlier Z) (fixed : tail.fixedFree)
    {z : ℝ} (limit : Tendsto (u ∘ p.project ∘ E.inputAt Z tail ∘ Z.anchors.point) atTop (𝓝 z)) :
    Tendsto (v ∘ E.inputAt Z tail ∘ Z.anchors.point) atTop (𝓝 z) := by
  obtain ⟨_, d, K, hd, _, bound⟩ := near
  obtain ⟨lim, _, _⟩ := equation.current calculus tail
  have large := (Endpoint.indexAt_strictMono tail).tendsto_atTop
  have small := (lim.pow accuracy).const_mul K
  rw [zero_pow (by omega : accuracy ≠ 0), mul_zero] at small
  have gap : Tendsto (fun i => v (E.inputAt Z tail (Z.anchors.point i)) -
      u (p.project (E.inputAt Z tail (Z.anchors.point i)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ small
    filter_upwards [large.eventually bound, tail.tracks_anchors.2.1.eventually
      (ball_mem_nhds _ hd)] with i hi ho
    rw [currentPower, Endpoint.inputAt_trans h tail]
    exact (hi _ ho (fixed i)).2.2.2.2
  have both := gap.add limit
  rw [zero_add] at both
  simpa only [Function.comp_def, sub_add_cancel] using both

theorem OrdinaryComparison.transfer (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (one : 1 ≤ accuracy)
    (track : Tracks U.anchors.point U.b (p.project ∘ E.anchors.point) s)
    (inside : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ U.field.core.realDomain)
    (f : PacketFormula (U.d + 1) U.n U.m U.k) (adm : Stage.wellFormed U.slots U.anchors f)
    (bounded : PacketFormula.BoundedNear U.anchors.point U.b (U.history.value f))
    {z : ℝ} (limit : Tendsto (U.history.value f ∘ U.anchors.point) atTop (𝓝 z))
    (near : R.OrdinaryComparison p accuracy (U.history.value f) v) :
    PacketFormula.BoundedNear E.anchors.point E.b v ∧
    Tendsto (v ∘ E.anchors.point) atTop (𝓝 z) := by
  obtain ⟨ok, result, _⟩ := (calculus.1 U).1 f adm
  have pos := result.2.2.2 bounded
  have all (Z : Endpoint source) (tail : E.Earlier Z) (fixed : tail.fixedFree) :
      Tendsto (v ∘ E.inputAt Z tail ∘ Z.anchors.point) atTop (𝓝 z) := by
    obtain ⟨tr, admitted⟩ := fixed.projection track inside
    exact near.limit_on_ordinary calculus equation one tail fixed
      (U.history.tendsto_value_tracking f ok pos result.1 tr admitted (limit.comp tr.1))
  constructor
  · have bound (Z : Endpoint source) (tail : E.Earlier Z) (fixed : tail.fixedFree) :=
      (all Z tail fixed).abs.eventually (ge_mem_nhds (lt_add_one _))
    obtain ⟨r, hr, ev⟩ := E.ordinary_of_suffix (fun y => |v y| ≤ |z| + 1) bound
    refine ⟨r, |z| + 1, hr, by positivity, ?_⟩
    filter_upwards [ev] with i hi t ht
    apply hi
    · have eq : E.field.ordinaryInput (Fin.append t (E.field.freeInput (E.anchors.point i))) = t :=
        funext fun _ => Fin.append_left _ _ _
      exact eq.symm ▸ mem_ball.mp ht
    · exact funext fun _ => Fin.append_right _ _ _
  · let first : E.Earlier E := Or.inl rfl
    have same : first.fixedFree := by
      intro i
      rw [Endpoint.inputAt_refl, Endpoint.indexAt_refl]
      rfl
    simpa only [Endpoint.inputAt_refl first, Function.id_comp] using all E first same

#print axioms OrdinaryComparison.limit_on_ordinary
#print axioms OrdinaryComparison.transfer

end Hilbert16.CleanRoom.LiftRequest
