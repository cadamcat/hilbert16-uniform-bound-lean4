import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AnchoredMap
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphPartials
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryColumns
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.TrackSolvedInput
import Hilbert16.CleanRoom.TrackedGraphColumns
import Hilbert16.CleanRoom.TrackedPullback
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationNumerics.Blocks
/-! # The common ordinary derivative of a dependent background

Follow the actual history from the ordinary frame through each
regular graph, ordinary change and restriction. In particular a
selection or a vanishing adjustment gives the same limiting
derivative at every sequence tracking the new anchors.
Source: `04-calculus.tex:197–221,356–402,561–586,675–687`,
`05-elimination.tex:120–155,319–332,354–372,387–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem StageChain.tracked_background (H : StageChain source free Y B)
    (i : Fin m) (dep : i ∉ range F.freeNode) : TrackedPartial B i := by
  induction H with
  | start O _ => exact TrackedPartial.initial O.frame
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let Z := Stage.store Y B f ok can
    have cut := Stage.store_restriction Y B f ok r can
    refine ih.restrict dep cut.real_subset ?_ ?_
    · intro x hx
      rw [← RealPacketField.scale_eq_real (Z 0) _ hx,
        ← RealPacketField.scale_eq_real (Y 0) _ (cut.real_subset hx)]
      exact scale_on_cut (X := Y 0) (Z := Z 0) cut hx
    · intro y t tr
      let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
      exact ⟨s ∘ t, Tracks.of_subsequence (a := B.point) (s := s) (tendsto_add_atTop_nat _) tr⟩
  | @move _ _ _ _ _ _ Y _ H M ok points ih =>
    refine ih.pull dep (M.input k) (fun x _ => (M.analytic x).differentiableAt)
      (fun _ hx => (M.actual Y ok 0 hx).1) ?_ ?_ ?_
    · intro x hx
      have step := ((M.calculate Y).get ok).property.2 0
      exact (step.2.2.1 x hx).2.trans (RealPacketField.scale_eq_real _ _ (M.actual Y ok 0 hx).1)
    · intro y t tr _
      rw [points.choose_spec] at tr
      exact ⟨t, Tracks.move_input M tr⟩
    · intro j
      obtain ⟨w, hw⟩ := M.ordinary_column k j
      exact ⟨w, fun _ _ => ⟨fun _ => w, tendsto_const_nhds, Eventually.of_forall fun _ => hw _⟩⟩
  | @implicit _ l _ q b u Y B H idx r reg ok s strict along ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    refine ih.pull dep J.input (fun _ hx => (J.analytic hx).differentiableAt)
      (fun _ hx => (J.actual 0 hx).1) ?_ ?_ ?_
    · intro x hx
      have eq := (J.2.2.2.property.2.1 0).real x hx
      exact eq.2.2.trans (RealPacketField.scale_eq_real _ _ eq.1)
    · intro y t tr inside
      rw [along.choose_spec] at tr
      exact ⟨s ∘ t, H.endpoint.history.tracks_solved_input J strict.tendsto_atTop tr inside⟩
    · intro j
      obtain ⟨w, hw⟩ := H.endpoint.history.graph_column J j
      refine ⟨w, ?_⟩
      intro y t track inside
      refine ⟨_, hw track inside, ?_⟩
      filter_upwards [inside] with t hx
      rw [J.input_derivative hx, map_add, graphUnknown_ordinary]
      congr 1
      rw [← source_single j k, graphSource_ordinary]
  | @adjust _ _ _ _ Y B H offset small fixed ok ih =>
    have diff : Tendsto (fun t => ok.choose.point t - B.point t) atTop (𝓝 0) := by
      simpa only [ok.choose_spec, add_sub_cancel_left] using small
    exact ih.restrict dep Subset.rfl (fun _ _ => rfl) fun tr =>
      ⟨_, (Tracks.adjust_iff diff B.ordinary_converges ok.choose.ordinary_converges).mp tr⟩
  | @narrow _ _ _ _ Y _ H U W h _ ih =>
    have cut := recutField_restriction U W (Y 0) (h.choose 0) (h.choose_spec.complex 0)
    refine ih.restrict dep cut.domain_subset ?_ (fun tr => ⟨_, tr⟩)
    intro x hx
    rw [← RealPacketField.scale_eq_real (Stage.cut Y U W h 0) _ hx,
      ← RealPacketField.scale_eq_real (Y 0) _ (cut.domain_subset hx)]
    exact cut.scale x hx
  | @subsequence _ _ _ _ Y B H s strict ih =>
    exact ih.restrict dep Subset.rfl (fun _ _ => rfl) fun tr =>
      ⟨_, Tracks.of_subsequence (a := B.point) strict.tendsto_atTop tr⟩

#print axioms StageChain.tracked_background

end Hilbert16.CleanRoom
