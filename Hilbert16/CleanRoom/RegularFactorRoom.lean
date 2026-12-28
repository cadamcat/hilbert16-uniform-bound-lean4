import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CorrectionBound
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryGrowth
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionInside
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomRestrict
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The regular multiplier on both comparison rooms

The positive limit on the chart persists on every sequence
with the same free coordinates. It also bounds the multiplier
away from zero on a sufficiently small independent ball.
Source: `05-elimination.tex:51–66,295–306,425–450,475–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {G : PacketFormula (E.d + 1) E.n E.m E.k}
  {ρ : ℕ → ℝ} {free : Fin cnt → Fin E.k} {v : StageWidth E}

theorem Correction.regular (test : Correction E (some G)) (ν : Space E.m)
    (strict : 0 < exponentOfCoordinates E.m ν) :
    Width.Regular E ⟨ν, strict, G⟩ := by
  have limit := test.tendsto_one
  obtain ⟨u, h, adm, ok, pos, _⟩ := test
  obtain rfl := eq_of_heq h
  exact ⟨adm, E.history.jet_bounded u ok pos [], 1, one_pos, limit⟩

theorem Width.Regular.ordinary_bounds (reg : v.Regular E)
    (calculus : Packages.FormulaPacketClosure source) :
    ∃ r ε K : ℝ, 0 < r ∧ 0 < ε ∧ 0 < K ∧
      ∀ᶠ i in atTop, ∀ x, dist (E.field.ordinaryInput x) E.b < r →
        E.field.freeInput x = E.field.freeInput (E.anchors.point i) →
        ε ≤ |E.history.value v.unit x| ∧ |E.history.value v.unit x| ≤ K := by
  obtain ⟨c, hc, limit⟩ := reg.2.2
  obtain ⟨ok, result, _⟩ := (calculus.1 E).1 v.unit reg.1
  have uniform : ∃ r : ℝ, 0 < r ∧
      ∀ᶠ i in atTop, ∀ x, dist (E.field.ordinaryInput x) E.b < r →
        E.field.freeInput x = E.field.freeInput (E.anchors.point i) →
        c / 2 ≤ |E.history.value v.unit x| ∧ |E.history.value v.unit x| ≤ c + 1 := by
    apply E.ordinary_of_suffix
    intro W tail _
    have conv := E.history.tendsto_value_tracking v.unit ok (result.2.2.2 reg.2.1) result.1
      tail.tracks_anchors (Eventually.of_forall fun i => tail.inside _ (W.anchors.admissible i))
      (limit.comp tail.tracks_anchors.1)
    have full := conv.abs
    rw [abs_of_pos hc] at full
    exact (full.eventually (le_mem_nhds (half_lt_self hc))).and
      (full.eventually (ge_mem_nhds (lt_add_one _)))
  obtain ⟨r, hr, bounds⟩ := uniform
  exact ⟨r, c / 2, c + 1, hr, half_pos hc, by positivity, bounds⟩

theorem Width.Regular.lower_room (reg : v.Regular E)
    (calculus : Packages.FormulaPacketClosure source)
    (power : 1 ≤ pw) (lim : Tendsto ρ atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice free E.anchors.point) E.field.core.realDomain) :
    ∃ ε : ℝ, 0 < ε ∧ RoomIn E.anchors.point ρ pw (frozenSlice free E.anchors.point)
      {x | ε ≤ |E.history.value v.unit x|} := by
  obtain ⟨d, hd, limit⟩ := reg.2.2
  obtain ⟨ok, result, _⟩ := (calculus.1 E).1 v.unit reg.1
  have cut := RoomIn.of_restriction result.1 E.anchors room (units.mono fun _ h => ⟨h.1.le, h.2⟩)
  have grow := E.history.growIn_value v.unit ok (result.2.2.2 reg.2.1) 1 lim (units.mono fun _ h => h.1)
    (frozenSlice free E.anchors.point) cut
  let Φ := fun (_ : ℕ) (x : Space (E.n + E.k)) (_ : Fin 1) => E.history.value v.unit x
  have lim' : Tendsto (fun i => Φ i (E.anchors.point i)) atTop (𝓝 fun _ => d) :=
    tendsto_pi_nhds.mpr fun _ => limit
  obtain ⟨c, hc, bound⟩ := ball_of_limit (Φ := Φ) (fun _ => grow) (frozenSlice_convex _ _)
    (Eventually.of_forall (frozenSlice_anchor _ _)) lim' power lim units (half_pos hd)
  refine ⟨d / 2, half_pos hd, c, hc, ?_⟩
  filter_upwards [bound] with i hi x hx
  have h := (dist_le_pi_dist _ _ (0 : Fin 1)).trans_lt (mem_ball.mp (hi x hx))
  rw [Real.dist_eq, abs_lt] at h
  change -(d / 2) < E.history.value v.unit x - d ∧ E.history.value v.unit x - d < d / 2 at h
  exact le_trans (by linarith : d / 2 ≤ E.history.value v.unit x) (le_abs_self _)

#print axioms Correction.regular
#print axioms Width.Regular.ordinary_bounds
#print axioms Width.Regular.lower_room

end Hilbert16.CleanRoom
