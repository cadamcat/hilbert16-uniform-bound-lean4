import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.BranchOneRoom
import Hilbert16.CleanRoom.Calculus.ChartFramePull
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ChartGrowth
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.OrdinaryImage
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.RealSquareAngularRead
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomGaps
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SlowCharts
import Hilbert16.CleanRoom.Calculus.SolvedSlotCore
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSlotSlow
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.RequestRooms.AngularRooms
/-! # The wide frame read in one room, and the solved chart with slow backgrounds in one room

Slow backgrounds in one neighbourhood pass to an affine image and to a chart with the same frame. A wide square of a
served chart whose equations are read in one neighbourhood for every order is read in one neighbourhood for every
order. Over such a square the wide chart of the solved slots has slow backgrounds of every order in one neighbourhood
as soon as the served chart has the room service.
Source: `03-separation.tex:91–98`; `04-calculus.tex:34–77,223–241,663–694,795–855,943–967`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth
open scoped Topology

section Images

variable {Tag Tag' : Type} {m n l k : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

/-- The preimage of a real neighbourhood under an affine image, cut to the ordinary room, is a real neighbourhood. -/
theorem RealNeighbourhood.of_image {C : PacketCore Tag F n b} {D : PacketCore Tag' F l c} {near : Set (ComplexSpace n)}
    (room : RealNeighbourhood C near) (M : OrdinaryImage b c) :
    RealNeighbourhood D (M.complex ⁻¹' near ∩ {z : ComplexSpace l | (fun j => (z j).re) ∈ D.ordinaryDomain}) := by
  have own := realPart_neighbourhood D.ordinaryDomain_open D.ordinary_contains
  exact ⟨(room.opened.preimage M.complex_continuous).inter own.1, ⟨by
    change M.complex (fun j => (c j : ℂ)) ∈ near
    rw [M.complex_real, M.real_germ]
    exact room.contains, own.2.1⟩, fun x hx => own.2.2 x hx.2⟩

/-- Slow backgrounds in one neighbourhood pass to an affine image, in the preimage of that neighbourhood.
Source: `04-calculus.tex:46–57,663–694`. -/
theorem SlowBackgroundsIn.of_image {C : PacketCore Tag F n b} {D : PacketCore Tag' F l c}
    {near : Set (ComplexSpace n)} {J : ℕ} (room : RealNeighbourhood C near) (slow : SlowBackgroundsIn C near J)
    (M : OrdinaryImage b c) (inside : ∀ x ∈ D.realDomain, M.input k x ∈ C.realDomain)
    (same : ∀ x ∈ D.realDomain, D.realBackgroundFunction x = C.realBackgroundFunction (M.input k x)) :
    SlowBackgroundsIn D (M.complex ⁻¹' near ∩ {z : ComplexSpace l | (fun j => (z j).re) ∈ D.ordinaryDomain}) J := by
  obtain ⟨jets, slowly⟩ := slow
  have newRoom := room.of_image (D := D) M
  have freeInside : D.freeDomain ⊆ C.freeDomain := by
    intro v hv
    have h := inside (Fin.append c v) ((D.real_domain_product _).mpr
      ⟨by simpa only [Fin.append_left] using D.ordinary_contains, by simpa only [Fin.append_right] using hv⟩)
    simpa only [OrdinaryImage.input, Fin.append_right] using ((C.real_domain_product _).mp h).2
  refine ⟨jets, ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder tuned O box compact fit range flat
  obtain ⟨K, H, positive, common, bound⟩ := slowly A jetOrder taylorOrder tuned (O.image M)
    (M.complex '' box) (compact.image M.complex_continuous)
    (image_subset_iff.mpr (fit.trans inter_subset_left))
    (fun i z hz => ⟨_, range i (O.half_subset hz), rfl⟩) (flat.image M)
  refine ⟨K, H, positive, common, fun i lower t before cut started ray ready r a low => ?_⟩
  have old := bound i lower t before cut started (fun s hs => freeInside (ray s hs)) ready r a low
  have germ : (fun s : ℝ => D.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) r) =ᶠ[𝓝 t]
      fun s : ℝ => C.realBackgroundFunction (freePathInput (A.test i).path ((O.image M).reference i) s) r := by
    filter_upwards [eventually_gt_nhds before] with s past
    have real := freePathInput_mem newRoom fit range ray i past
    rw [same _ real, M.input_freePath]
    rfl
  rw [germ.iteratedDeriv_eq a]
  exact old

/-- Slow backgrounds in one neighbourhood pass to a chart with the same frame on a smaller real room. -/
theorem SlowBackgroundsIn.of_frame {C D : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {J : ℕ}
    (room : RealNeighbourhood C near) (slow : SlowBackgroundsIn C near J)
    (background : D.background = C.background) (lift : D.realLift = C.realLift)
    (inside : D.realDomain ⊆ C.realDomain) :
    SlowBackgroundsIn D ((OrdinaryImage.id b).complex ⁻¹' near ∩
      {z : ComplexSpace n | (fun j => (z j).re) ∈ D.ordinaryDomain}) J :=
  SlowBackgroundsIn.of_image room slow (OrdinaryImage.id b) (fun x hx => by rw [OrdinaryImage.id_input]; exact inside hx)
    fun x hx => by rw [OrdinaryImage.id_input]; exact realBackground_of_frame background lift inside hx

/-- A service with the starts and one lead per class at one order of the background jets serves at every larger order.
Source: `04-calculus.tex:46–77,795–855`. -/
theorem JointGrowth.ServesStartsLed.raise {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order order' : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b}
    (h : JointGrowth.ServesStartsLed K mark order power near jets W) (le : order ≤ order') :
    JointGrowth.ServesStartsLed K mark order' power near jets W := by
  obtain ⟨lead, lead0, serve⟩ := h
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨side, serveAt⟩ := serve W' same below
  refine ⟨side, fun A weight joins jet taylor back angular tuned inner less powers near' X held fit => ?_⟩
  let X' : FrameTrials K near' order A :=
    { X with background_jets := fun i l a ha => X.background_jets i l a (ha.trans le) }
  obtain ⟨far, common, serving⟩ := serveAt A weight joins jet taylor back angular tuned inner less powers X' held fit
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S, pathS, startS⟩ := serving κ index ready
  exact ⟨{ S with }, pathS, startS⟩

end Images

section Wide

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

/-- A wide square whose equations are read on the chart in one neighbourhood for every order is read in one
neighbourhood for every order. Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
theorem WideSquare.oneRoomReads {W : WideChart S.context} (X : WideSquare S W)
    (reads : ∀ c, AtlasFarReadsFrom W.chart (P.equation c).toPacketAtlas
      (squareRealJetDemand (CoreSquare.squareBase m n q k (Fin.append b u)) 0)) :
    X.square.OneRoomReads := by
  refine X.square.oneRoomReads X.level_nonneg ?_ fun c => ?_
  · rw [X.context]
    exact fun _ h => h
  · rw [X.context, X.square.atlas c]
    exact reads c

/-- Over a served chart with the room service, equations with angular laws of one room are read on the chart in one
neighbourhood for every order. Source: `03-separation.tex:91–98`; `04-calculus.tex:46–77,197–241,494–605`. -/
theorem farReadsFrom_equations {V : ServedChart S.context} {near : Set (ComplexSpace (n + q))}
    (service : RoomService V near) (laws : ∀ c, AngularRoomLaw V (S.tuple.core c)) (c : Fin q) :
    AtlasFarReadsFrom V.chart (P.equation c).toPacketAtlas
      (squareRealJetDemand (CoreSquare.squareBase m n q k (Fin.append b u)) 0) := by
  have h := (laws c).farReadsFrom service S.contextData.regime V.level_nonneg V.region
    ((S.tuple.background c).trans V.background.symm) ((S.tuple.logarithm c).trans V.logarithm.symm)
    (squareRealJetDemand (CoreSquare.squareBase m n q k (Fin.append b u)) 0)
    (CoreSquare.squareBase_germ m n q k _ 0)
  rwa [S.equations c] at h

variable {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- Over a wide square read in one room, the wide chart of the solved slots has slow backgrounds up to every bound of
the orders, in one neighbourhood for each bound, when the served chart has the room service: the square is read per
bound of the orders.
Source: `04-calculus.tex:46–77,663–694,795–855,943–967`. -/
theorem SheetGraph.wideChartCore_slowIn (G : SheetGraph X L weight) (oneRoom : X.square.OneRoomReads)
    {near : Set (ComplexSpace (n + q))} (service : RoomService V near) (anchors : PacketRegimeWitness C₀) :
    ∀ top : ℕ, ∃ near' : Set (ComplexSpace n), RealNeighbourhood G.wideChartCore near' ∧
      ∀ J ≤ top, SlowBackgroundsIn G.wideChartCore near' J := by
  let old := (OrdinaryImage.id (Fin.append b u)).complex ⁻¹' near ∩
    {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ X.square.context.ordinaryDomain}
  have room₂ : RealNeighbourhood X.square.context old := by
    have h := service.neighbourhood.of_image (D := X.square.context) (OrdinaryImage.id (Fin.append b u))
    exact h
  have slowly (J : ℕ) : SlowBackgroundsIn X.square.context old J := by
    have inside : X.square.context.realDomain ⊆ V.chart.realDomain := by
      rw [X.context]
      exact X.inside.2.2.2
    have background : X.square.context.background = V.chart.background := by rw [X.context]; rfl
    have lift : X.square.context.realLift = V.chart.realLift := by rw [X.context]; rfl
    exact SlowBackgroundsIn.of_frame service.neighbourhood (service.slow J) background lift inside
  refine CoreSquare.slowBackgrounds_oneRoom X.square oneRoom room₂ slowly anchors G.room G.wide G.wideChartCore
    (fun y hy => G.wide_source hy) G.wideChartCore_free_inside fun x _ => ?_
  show V.chart.realBackgroundFunction (realOrdinaryGraphInput x (G.wide.value x)) =
    X.square.context.realBackgroundFunction (realOrdinaryGraphInput x (G.wide.value x))
  rw [X.context]
  rfl

/-- The leads of the solved gaps over the wide sheet room: for each Taylor order for the frame, and below one ceiling of
the joins fixed before the orders, over an old service with one ceiling, for the rooms of the service.
Source: `03-separation.tex:200–202,461–482,1380–1389`; `04-calculus.tex:46–77,423–427,795–869`. -/
def SheetGraph.WideGapsLeads (G : SheetGraph X L weight) (ceilingOld : Fin m → ℝ) : Prop :=
  (∀ t : ℕ, G.RoomSolvedGapsLeads G.wideSheetRoom (max G.order (max 24 t)) (max 24 t) Finset.univ) ∧
    G.OneRoomGapsLeads G.wideSheetRoom ceilingOld (concentricRoom (Fin.append b u) one_pos).larger Finset.univ

/-- The leads of the solved gaps over the wide sheet room come from the band reads of the laws of one room, with one
lead per class and the ceiling of the angles before the orders, and from the room service of the served chart: the leads
of the frame from the reads over the chart and the growth of the frame of the graph, the leads of the rooms below the
one ceiling of the service.
Source: `03-separation.tex:91–94,191–204,461–482,1380–1389`; `04-calculus.tex:46–77,423–427,795–869`. -/
theorem SheetGraph.wideGapsLeads (G : SheetGraph X L weight) (oneRoom : X.square.OneRoomReads)
    {near : Set (ComplexSpace (n + q))} (service : JointGrowth.RoomService V near) (weight0 : 0 ≤ weight)
    (hold : G.old = V.mark) (horder : V.order ≤ G.order) (hpower : G.power = V.power)
    (reads : ∀ c, RoomReadLeads (S.tuple.core c) V.chart V.power V.mark) : G.WideGapsLeads service.oneCeiling := by
  have reads' : ∀ c, RoomReadLeads (S.tuple.core c) V.toWideChart.chart G.power G.old := fun c => by
    rw [hpower, hold]
    exact reads c
  -- the service below its one ceiling, at the order of the graph
  have floorServes : ∀ T : ℕ, ∃ jets : ℕ, ∀ Wf : PacketRequest m (n + q) k (Fin.append b u), Wf.jetOrder ≤ T →
      Wf.taylorOrder ≤ T → (∀ j, Wf.maximumJoinEpsilon j ≤ service.oneCeiling j) →
      JointGrowth.ServesStartsLed V.toWideChart.chart G.old G.order G.power near jets Wf := fun T => by
    refine ⟨service.jets T, fun Wf jet taylor below => ?_⟩
    rw [hold, hpower]
    exact (service.servesStartsLed T Wf jet taylor below).raise horder
  have serves : OrderJetCeilings (JointGrowth.ServesStartsLed V.toWideChart.chart G.old G.order G.power near) :=
    fun T => by
      obtain ⟨jets, all⟩ := floorServes T
      exact ⟨service.oneCeiling, jets, service.ceiling_positive T, all⟩
  have inRoom : complexify (Fin.append b u) ∈ (concentricRoom (Fin.append b u) one_pos).larger := by
    change complexify (Fin.append b u) ∈ Metric.ball (complexify (Fin.append b u)) (2 * 1)
    exact Metric.mem_ball_self (by norm_num)
  exact ⟨fun t => G.exists_roomSolvedGaps G.wideSheetRoom weight0 (fun c => (reads' c).chartReads)
      G.serve.frameGrowth (max G.order (max 24 t)) (max 24 t) ((by norm_num : 2 ≤ 24).trans (le_max_left 24 t))
      Finset.univ,
    G.exists_oneRoomSolvedGaps G.wideSheetRoom weight0 oneRoom serves service.neighbourhood.opened
      service.neighbourhood.contains reads' (concentricRoom (Fin.append b u) one_pos).larger_open inRoom Finset.univ
      (service.ceiling_positive 0) floorServes⟩

/-- Over a wide square read in one room, the wide chart of the solved slots of a graph built from a served chart with the
room service has a served chart with the room services, one ceiling of the angles fixed before the orders and one
neighbourhood for each bound of the orders, when the old equations have angular laws of one room and the solved gaps
have their leads below the one ceiling of the old service.
Source: `03-separation.tex:200–202`; `04-calculus.tex:34–77,423–427,663–694,795–855,905–1004`. -/
theorem SheetGraph.wideChartCore_roomService_of (G : SheetGraph X L weight) (oneRoom : X.square.OneRoomReads)
    {near : Set (ComplexSpace (n + q))} (service : JointGrowth.RoomService V near) (anchors : PacketRegimeWitness C₀)
    (weight0 : 0 ≤ weight) (hold : G.old = V.mark) (horder : V.order ≤ G.order) (hpower : G.power = V.power)
    (laws : ∀ c, AngularRoomLaw V (S.tuple.core c)) (leads : G.WideGapsLeads service.oneCeiling) :
    ∃ (V' : ServedChart G.wideChartCore) (near' : ℕ → Set (ComplexSpace n)), JointGrowth.RoomServices V' near' ∧
      V'.mark = (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) ∧ V'.order = 7 ∧
      V'.toWideChart.chart = G.wideChartCore := by
  choose nearZ realZ slowZ using G.wideChartCore_slowIn oneRoom service anchors
  have laws' : ∀ c, AngularRoomChartLaw (S.tuple.core c) V.toWideChart.chart G.power G.old := fun c => by
    rw [hpower, hold]
    exact laws c
  exact G.wideChartCore_roomService anchors weight0 oneRoom service.oneCeiling (service.ceiling_positive 0)
    service.neighbourhood.opened service.neighbourhood.contains laws' realZ slowZ leads.1 leads.2

/-- The service in one neighbourhood passes to every wide chart of another packet with the same chart.
Source: `04-calculus.tex:34–77,663–694`. -/
theorem JointGrowth.RoomServes.transfer {T₁ : Type} {C C' : PacketCore T₁ F n b} {V : ServedChart C}
    {near : Set (ComplexSpace n)} (S : JointGrowth.RoomServes V near) (D : WideChart C')
    (chart : D.chart = V.toWideChart.chart) :
    ∃ V' : ServedChart C', JointGrowth.RoomServes V' near ∧ V'.mark = V.mark ∧ V'.order = V.order ∧
      V'.toWideChart.chart = D.chart := by
  have serves : ServesFramePowers D.chart V.mark V.order V.power := by rw [chart]; exact V.serves_at_power
  have firsts : FirstMarks D.chart V.mark := by rw [chart]; exact V.first_mark
  refine ⟨{ D with
    mark := V.mark, order := V.order, power := V.power, room := V.room, serves_at_power := serves, first_mark := firsts },
    ⟨?_, fun J => ?_, ?_⟩, rfl, rfl, rfl⟩
  · show RealNeighbourhood D.chart near
    rw [chart]
    exact S.neighbourhood
  · show JointGrowth.SlowBackgroundsIn D.chart near J
    rw [chart]
    exact S.slow J
  · show OrderCeilings (JointGrowth.ServesRequestIn D.chart V.mark V.order V.power near)
    rw [chart]
    exact S.serves

/-- The room service passes to every wide chart of another packet with the same chart.
Source: `04-calculus.tex:34–77,663–694`. -/
theorem JointGrowth.RoomService.transfer {T₁ : Type} {C C' : PacketCore T₁ F n b} {V : ServedChart C}
    {near : Set (ComplexSpace n)} (S : JointGrowth.RoomService V near) (D : WideChart C')
    (chart : D.chart = V.toWideChart.chart) :
    ∃ V' : ServedChart C', JointGrowth.RoomService V' near ∧ V'.mark = V.mark ∧ V'.order = V.order ∧
      V'.toWideChart.chart = D.chart := by
  have serves : ServesFramePowers D.chart V.mark V.order V.power := by rw [chart]; exact V.serves_at_power
  have firsts : FirstMarks D.chart V.mark := by rw [chart]; exact V.first_mark
  refine ⟨{ D with
    mark := V.mark, order := V.order, power := V.power, room := V.room, serves_at_power := serves, first_mark := firsts },
    ⟨?_, fun J => ?_, ?_⟩, rfl, rfl, rfl⟩
  · show RealNeighbourhood D.chart near
    rw [chart]
    exact S.neighbourhood
  · show JointGrowth.SlowBackgroundsIn D.chart near J
    rw [chart]
    exact S.slow J
  · show ∃ depth : JointGrowth.RayDepth D.chart, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ T : ℕ, ∃ jets : ℕ,
      ∀ power : ℝ, 2 < power → power ≤ V.power → ∀ W : PacketRequest m n k b,
        W.jetOrder ≤ T → W.taylorOrder ≤ T → (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) →
          JointGrowth.ServesRoomsWith D.chart V.mark V.order power near depth jets W
    rw [chart]
    exact S.rooms

/-- The room services pass to every wide chart of another packet with the same chart.
Source: `04-calculus.tex:34–77,663–694`. -/
theorem JointGrowth.RoomServices.transfer {T₁ : Type} {C C' : PacketCore T₁ F n b} {V : ServedChart C}
    {near : ℕ → Set (ComplexSpace n)} (S : JointGrowth.RoomServices V near) (D : WideChart C')
    (chart : D.chart = V.toWideChart.chart) :
    ∃ V' : ServedChart C', JointGrowth.RoomServices V' near ∧ V'.mark = V.mark ∧ V'.order = V.order ∧
      V'.toWideChart.chart = D.chart := by
  have serves : ServesFramePowers D.chart V.mark V.order V.power := by rw [chart]; exact V.serves_at_power
  have firsts : FirstMarks D.chart V.mark := by rw [chart]; exact V.first_mark
  refine ⟨{ D with
    mark := V.mark, order := V.order, power := V.power, room := V.room, serves_at_power := serves, first_mark := firsts },
    ⟨fun T => ?_, fun T J le => ?_, ?_⟩, rfl, rfl, rfl⟩
  · show RealNeighbourhood D.chart (near T)
    rw [chart]
    exact S.neighbourhood T
  · show JointGrowth.SlowBackgroundsIn D.chart (near T) J
    rw [chart]
    exact S.slow T J le
  · show ∃ depth : JointGrowth.RayDepth D.chart, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ T : ℕ, ∃ jets : ℕ,
      ∀ power : ℝ, 2 < power → power ≤ V.power → ∀ W : PacketRequest m n k b,
        W.jetOrder ≤ T → W.taylorOrder ≤ T → (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) →
          JointGrowth.ServesRoomsWith D.chart V.mark V.order power (near T) depth jets W
    rw [chart]
    exact S.rooms

/-- Over a wide square read in one room, every solved slot of an old scalar which restricts the context has a served
chart with the room services, one neighbourhood for each bound of the orders, on a graph built from a served chart with
the room service.
Source: `04-calculus.tex:34–77,210–241,663–694,905–1004`. -/
theorem SheetGraph.slotCore_roomService_of (G : SheetGraph X L weight) (oneRoom : X.square.OneRoomReads)
    {near : Set (ComplexSpace (n + q))} (service : JointGrowth.RoomService V near) (anchors : PacketRegimeWitness C₀)
    (weight0 : 0 ≤ weight) (hold : G.old = V.mark) (horder : V.order ≤ G.order) (hpower : G.power = V.power)
    (laws : ∀ c, AngularRoomLaw V (S.tuple.core c)) (leads : G.WideGapsLeads service.oneCeiling)
    (Q : RealPacketField Tag F (n + q) (Fin.append b u)) (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain) :
    ∃ (V' : ServedChart (G.slotCore Q restrict inside)) (near' : ℕ → Set (ComplexSpace n)),
      JointGrowth.RoomServices V' near' ∧
      V'.mark = (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) ∧ V'.order = 7 ∧
      V'.toWideChart.chart = G.wideChartCore := by
  obtain ⟨V₁, near', S₁, mark, order, chartEq⟩ :=
    G.wideChartCore_roomService_of oneRoom service anchors weight0 hold horder hpower laws leads
  let D : WideChart (G.slotCore Q restrict inside) :=
    { chart := G.wideChartCore
      background := G.wideChartCore_background Q restrict inside
      logarithm := G.wideChartCore_logarithm Q restrict inside
      lift := G.wideChartCore_lift Q restrict inside
      level := G.level
      level_nonneg := G.level_nonneg
      region := subset_rfl
      slow := by rw [← chartEq]; exact V₁.slow
      served := by rw [← chartEq]; exact V₁.served }
  obtain ⟨V', S', mark', order', chart'⟩ := S₁.transfer D chartEq.symm
  exact ⟨V', near', S', mark'.trans mark, order'.trans order, chart'⟩

/-- A square over a served chart with the room service, whose equations have angular laws of one room, has a graph of
recorded sheets with the marks, the power and at least the order of the chart, on which every solved slot of an old
scalar which restricts the context has a served chart with the room services, one neighbourhood for each bound of the
orders. Source: `03-separation.tex:91–98`; `04-calculus.tex:34–77,210–241,663–694,795–855,905–1004`. -/
theorem exists_solvedSlots_roomService {near : Set (ComplexSpace (n + q))} (service : JointGrowth.RoomService V near)
    (laws : ∀ c, AngularRoomLaw V (S.tuple.core c)) (X : WideSquare S V.toWideChart) (L : OrdinaryImplicitLimit P)
    {weight : ℝ} (weight0 : 0 ≤ weight) (leads : ∀ G : SheetGraph X L weight, G.WideGapsLeads service.oneCeiling) :
    ∃ G : SheetGraph X L weight, G.power = V.power ∧ G.old = V.mark ∧ V.order ≤ G.order ∧
      ∀ (Q : RealPacketField Tag F (n + q) (Fin.append b u)) (restrict : PacketRestriction S.context Q.core)
        (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain),
        ∃ (V' : ServedChart (G.slotCore Q restrict inside)) (near' : ℕ → Set (ComplexSpace n)),
          JointGrowth.RoomServices V' near' ∧
          V'.mark = (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) ∧ V'.order = 7 ∧
          V'.toWideChart.chart = G.wideChartCore := by
  obtain ⟨G, hpower, hold, horder⟩ := exists_sheetGraph_marked X L weight0
  have oneRoom : X.square.OneRoomReads := X.oneRoomReads fun c => farReadsFrom_equations service laws c
  exact ⟨G, hpower, hold, horder, fun Q restrict inside =>
    G.slotCore_roomService_of oneRoom service S.contextData.regime weight0 hold horder hpower laws (leads G) Q restrict
      inside⟩

end Wide

#print axioms SlowBackgroundsIn.of_image
#print axioms WideSquare.oneRoomReads
#print axioms farReadsFrom_equations
#print axioms JointGrowth.ServesStartsLed.raise
#print axioms SheetGraph.wideChartCore_slowIn
#print axioms SheetGraph.wideGapsLeads
#print axioms SheetGraph.wideChartCore_roomService_of
#print axioms JointGrowth.RoomServes.transfer
#print axioms JointGrowth.RoomService.transfer
#print axioms JointGrowth.RoomServices.transfer
#print axioms SheetGraph.slotCore_roomService_of
#print axioms exists_solvedSlots_roomService

end Hilbert16.CleanRoom
