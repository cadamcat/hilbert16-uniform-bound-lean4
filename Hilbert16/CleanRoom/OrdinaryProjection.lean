import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionBound
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Projection on the ordinary neighborhood at fixed free coordinates

An ordinary adjustment changes no free component. The projected
point stays in the admitted free domain of the selected center
and tracks its ordinary base. This uses the free inputs of the
actual comparison and no common radius in the free directions.
Source: `05-elimination.tex:264–281,425–435,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k extra : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U W Z : Endpoint source}
  {s : ℕ → ℕ} {p : CommonInputs U W extra}
  {G : PacketFormula (W.d + 1) W.n W.m W.k}

theorem Endpoint.Earlier.fixedFree.projection {tail : W.Earlier Z} (fixed : tail.fixedFree)
    (track : Tracks U.anchors.point U.b (p.project ∘ W.anchors.point) s)
    (inside : ∀ᶠ i in atTop, p.project (W.anchors.point i) ∈ U.field.core.realDomain) :
    let x := p.project ∘ W.inputAt Z tail ∘ Z.anchors.point
    Tracks U.anchors.point U.b x (s ∘ W.indexAt Z tail) ∧
      ∀ᶠ i in atTop, x i ∈ U.field.core.realDomain := by
  intro x
  have large := (Endpoint.indexAt_strictMono tail).tendsto_atTop
  have ord : Tendsto (U.field.ordinaryInput ∘ x) atTop (𝓝 U.b) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have limit := tendsto_pi_nhds.mp tail.tracks_anchors.2.1 (p.ordinary j)
    simp only [x, Function.comp_apply, RealPacketField.ordinaryInput, CommonInputs.project,
      Fin.append_left]
    rw [← p.base j]
    exact limit
  have same (i) (j : Fin U.k) : x i (Fin.natAdd U.n j) =
      p.project (W.anchors.point (W.indexAt Z tail i)) (Fin.natAdd U.n j) := by
    simp only [x, Function.comp_apply, CommonInputs.project, Fin.append_right]
    exact congrFun (fixed i) _
  refine ⟨⟨track.1.comp large, ord, ?_⟩, ?_⟩
  · intro ε he
    filter_upwards [large.eventually (track.2.2 ε he)] with i hi j
    rw [same]
    exact hi j
  · filter_upwards [large.eventually inside, ord.eventually
      (U.field.core.ordinaryDomain_open.mem_nhds U.field.core.ordinary_contains)] with i hi ho
    apply (U.field.core.real_domain_product _).mpr
    exact ⟨ho, (funext (same i)).symm ▸ ((U.field.core.real_domain_product _).mp hi).2⟩

theorem Correction.one_on_suffix (test : Correction W (some G)) (tail : W.Earlier Z) :
    Tendsto (W.history.value G ∘ W.inputAt Z tail ∘ Z.anchors.point) atTop (𝓝 1) := by
  have limit := test.tendsto_one
  obtain ⟨g, eq, _, ok, pos, _⟩ := test
  obtain rfl := eq_of_heq eq
  have cut := (W.history.packet_result g (Option.some_get ok).symm).1
  exact W.history.tendsto_value_tracking g ok pos cut tail.tracks_anchors
    (Eventually.of_forall fun i => tail.inside _ (Z.anchors.admissible i))
    (limit.comp tail.tracks_anchors.1)

#print axioms Endpoint.Earlier.fixedFree.projection
#print axioms Correction.one_on_suffix

end Hilbert16.CleanRoom
