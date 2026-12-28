import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.PrimitiveRealization
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RetestHistories
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawAppendRecut
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Restriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedSourceRetention
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Data
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
/-! # Matched rooms on a smaller room of the new packet

A recut of the new packet which holds a tail of its regime is the restricted core of a product room
(`Refinement.recutRoom`). Its restricted datum keeps the uniform forward laws (`Refinement.uniformDatumOn_restricted`),
and an anchor family of a cut request, taken along a tail, is an anchor family of the restricted datum
(`Refinement.RetestAnchorFamily.restrict`). So the selection of the datum and the matched rooms pass to every recut
which restricts the packet (`Refinement.MatchedRooms.recut_of_restriction`).
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,1107–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.OneRateLayers
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {T : Type} {M N L : ℕ} {F' : FlagSignature M L} {b' : Space N} {K : PacketCore T F' N b'}

/-- The product room of a recut which holds a point. -/
def recutRoom {U : Set (Space N)} {W : Set (Space L)} (inside : Inside K U W) (x : Space (N + L))
    (hx : x ∈ productSet U W) : ProductRoom K where
  ordinary := U
  ordinary_open := inside.1
  ordinary_contains := inside.2.1
  ordinary_subset := fun y hy => by
    have mem : Fin.append y (fun j => x (Fin.natAdd N j)) ∈ productSet U W := by
      simp only [productSet, mem_ofPred_eq, Fin.append_left, Fin.append_right]
      exact ⟨hy, hx.2⟩
    simpa only [Fin.append_left, Fin.append_right] using ((K.real_domain_product _).mp (inside.2.2.2 mem)).1
  free := W
  free_open := inside.2.2.1
  free_subset := fun v hv => by
    have mem : Fin.append b' v ∈ productSet U W := by
      simp only [productSet, mem_ofPred_eq, Fin.append_left, Fin.append_right]
      exact ⟨inside.2.1, hv⟩
    simpa only [Fin.append_left, Fin.append_right] using ((K.real_domain_product _).mp (inside.2.2.2 mem)).2

/-- The restricted core of the product room of a recut is the recut. -/
theorem recutRoom_core {U : Set (Space N)} {W : Set (Space L)} (inside : Inside K U W) (x : Space (N + L))
    (hx : x ∈ productSet U W) : (recutRoom inside x hx).core = recut K U W inside :=
  rfl

/-- The restricted datum keeps the uniform forward laws. -/
theorem uniformDatumOn_restricted (room : ProductRoom K) {D : PacketData K} (h : UniformDatumOn D)
    (points : PacketRegimeWitness room.core) : UniformDatumOn (room.restrictedData D points) := by
  obtain ⟨⟨supply⟩, cuts, rebase, growth, full⟩ := h
  obtain ⟨stored, domains⟩ := room.restrictedData_sourceRetention D points cuts rebase
  refine ⟨restriction_complexSupply room D points supply, stored, domains, ?_,
    fullForwardData_restrictedData room D points full⟩
  intro history label refined
  exact room.toLabelGrowth (growth history label refined)

/-- An anchor family of a cut request, along a tail of the old regime, is an anchor family of the restricted datum. -/
def RetestAnchorFamily.restrict (room : ProductRoom K) {D : PacketData K} {B : PacketRegimeWitness K}
    (points : PacketRegimeWitness room.core) (N₀ : ℕ) (tail : ∀ q, points.point q = B.point (q + N₀))
    (R : PacketRequest M N L b') (family : RetestAnchorFamily D B (room.cut R)) :
    RetestAnchorFamily (room.restrictedData D points) points R :=
  ⟨fun q => family.val (q + N₀), by
    obtain ⟨targets, tests, offset, onB, attached⟩ := family.property
    have far (q : ℕ) : N₀ ≤ tests.subsequence (q + N₀) :=
      (Nat.le_add_left N₀ q).trans (tests.strictMono.id_le (q + N₀))
    let targets' : PacketTargets room.core (D.plan (room.cut R)).working :=
      { firstBand := targets.firstBand
        firstBand_zero := targets.firstBand_zero
        point := fun q => targets.point (q + N₀)
        point_admissible := fun q => by
          have h := points.admissible (q + offset)
          rw [tail, show q + offset + N₀ = q + N₀ + offset by omega, ← onB] at h
          exact h
        lift := fun q => targets.lift (q + N₀)
        lift_real := fun q => targets.lift_real (q + N₀)
        central := fun q => targets.central (q + N₀)
        logarithm := fun q i => targets.logarithm (q + N₀) i
        background := fun q i => targets.background (q + N₀) i
        logarithm_real := fun q i => targets.logarithm_real (q + N₀) i
        background_real := fun q i => targets.background_real (q + N₀) i
        ordinary_range := fun q => targets.ordinary_range (q + N₀)
        flag := targets.flag.tail N₀
        flag_saturated := targets.flag_saturated.tail N₀
        flag_scale := fun q i => targets.flag_scale (q + N₀) i
        flag_background := fun q i => targets.flag_background (q + N₀) i }
    let tests' : IndependentAnchorTests targets' (D.plan (room.cut R)).comparisons :=
      { subsequence := fun q => tests.subsequence (q + N₀) - N₀
        strictMono := fun a c h => by
          have h₁ := tests.strictMono (Nat.add_lt_add_right h N₀)
          have h₂ := far a
          show tests.subsequence (a + N₀) - N₀ < tests.subsequence (c + N₀) - N₀
          omega
        family := tests.family.reindex (· + N₀)
        evaluation := fun q => room.toEval (tests.evaluation (q + N₀))
        comparisons := tests.comparisons
        coverage := by
          obtain ⟨H, hH, cover⟩ := tests.coverage
          exact ⟨H, hH, fun q z w => cover (q + N₀) z w⟩
        anchor_input := fun q => by
          show _ = fun j => (targets.point (tests.subsequence (q + N₀) - N₀ + N₀) j : ℂ)
          rw [Nat.sub_add_cancel (far q)]
          exact tests.anchor_input (q + N₀)
        anchor_room := fun q sign => tests.anchor_room (q + N₀) sign
        anchor_lift := fun q sign => by
          show _ = targets.lift (tests.subsequence (q + N₀) - N₀ + N₀)
          rw [Nat.sub_add_cancel (far q)]
          exact tests.anchor_lift (q + N₀) sign
        anchors_far := fun e he => (tests.anchors_far e he).comp (tendsto_add_atTop_nat N₀)
        threshold_clockFree := tests.threshold_clockFree }
    refine ⟨targets', tests', offset, fun q => ?_, fun q => ⟨(attached (q + N₀)).1, (attached (q + N₀)).2.1,
      (attached (q + N₀)).2.2⟩⟩
    show targets.point (q + N₀) = points.point (q + offset)
    rw [onB, tail, show q + N₀ + offset = q + offset + N₀ by omega]⟩

/-- The histories of an anchor family restricted along a tail are histories of the old family. -/
theorem RetestAnchorFamily.restrict_history (room : ProductRoom K) {D : PacketData K} {B : PacketRegimeWitness K}
    (points : PacketRegimeWitness room.core) (N₀ : ℕ) (tail : ∀ q, points.point q = B.point (q + N₀))
    (R : PacketRequest M N L b') (family : RetestAnchorFamily D B (room.cut R)) (q : ℕ) :
    (RetestAnchorFamily.restrict room points N₀ tail R family).history q = family.history (q + N₀) :=
  rfl

/-- A step of the restricted datum's continuation tree is a step of the old one. -/
theorem RetestHistoryStep.of_restricted (room : ProductRoom K) {D : PacketData K}
    (points : PacketRegimeWitness room.core) {h after : D.availability.History}
    (step : RetestHistoryStep (room.restrictedData D points) h after) : RetestHistoryStep D h after :=
  step

/-- A history selected by the restricted families is selected by the old families of the cut requests. -/
theorem SelectedRetestHistory.of_restricted (room : ProductRoom K) {D : PacketData K} {B : PacketRegimeWitness K}
    (points : PacketRegimeWitness room.core) (N₀ : ℕ) (tail : ∀ q, points.point q = B.point (q + N₀))
    (selected : ∀ R, RetestAnchorFamily D B R) {h : D.availability.History}
    (sel : SelectedRetestHistory (fun R => RetestAnchorFamily.restrict room points N₀ tail R (selected (room.cut R)))
      h) : SelectedRetestHistory selected h := by
  obtain ⟨R, q, path⟩ := sel
  -- a step of the restricted tree is a step of the old one (`RetestHistoryStep.of_restricted`), definitionally
  exact ⟨room.cut R, q + N₀, path⟩

/-! ### The selection on the restricted datum -/

variable {m : ℕ} {node : Fin m ↪o Fin M}

section Selection

variable (room : ProductRoom K) {D : PacketData K} {B : PacketRegimeWitness K}
  (points : PacketRegimeWitness room.core) (N₀ : ℕ) (tail : ∀ q, points.point q = B.point (q + N₀))

/-- The restricted families of the cut requests. -/
abbrev restrictedSelection (selected : ∀ R, RetestAnchorFamily D B R) :
    ∀ R, RetestAnchorFamily (room.restrictedData D points) points R :=
  fun R => RetestAnchorFamily.restrict room points N₀ tail R (selected (room.cut R))

end Selection

/-- The selection of a datum passes to the restricted datum along a tail of its regime.
Source: `03-separation.tex:91–147`; `04-calculus.tex:95–134,1107–1144`. -/
theorem RetestSelection.restrict (room : ProductRoom K) {D : PacketData K} {B : PacketRegimeWitness K}
    (points : PacketRegimeWitness room.core) (N₀ : ℕ) (tail : ∀ q, points.point q = B.point (q + N₀))
    (h : RetestSelection node B D) : RetestSelection node points (room.restrictedData D points) := by
  obtain ⟨selected, unused, planned⟩ := h
  exact ⟨restrictedSelection room points N₀ tail selected,
    fun hist sel => unused hist (SelectedRetestHistory.of_restricted room points N₀ tail selected sel),
    fun R ι A covers rooms seed i => planned (room.cut R) ι A covers rooms (fun i => room.ofFlagEval (seed i)) i⟩

/-- The matched rooms of a packet pass to a recut along a tail of the regime.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–134,1107–1144`. -/
theorem MatchedRooms.recut {B : PacketRegimeWitness K} (h : MatchedRooms node B) {U : Set (Space N)}
    {W : Set (Space L)} (inside : Inside K U W) (points : PacketRegimeWitness (recut K U W inside)) (N₀ : ℕ)
    (tail : ∀ q, points.point q = B.point (q + N₀)) : MatchedRooms node points := by
  obtain ⟨D, uniform, selection⟩ := h
  let room := recutRoom inside (points.point 0) (points.admissible 0)
  exact ⟨room.restrictedData D points, uniformDatumOn_restricted room uniform points,
    selection.restrict room points N₀ tail⟩

/-- The matched rooms pass to a recut which restricts the packet: a regime of the recut is a tail of the given one.
Source: `03-separation.tex:91–147`; `04-calculus.tex:95–134,1107–1144`. -/
theorem MatchedRooms.recut_of_restriction {B : PacketRegimeWitness K} (h : MatchedRooms node B)
    {U : Set (Space N)} {W : Set (Space L)} (inside : Inside K U W)
    (cut : PacketRestriction K (CleanRoom.recut K U W inside)) :
    ∃ points : PacketRegimeWitness (CleanRoom.recut K U W inside), MatchedRooms node points := by
  obtain ⟨N₀, points, tail⟩ := Hilbert16.EliminationCharts.packetRestriction_regime_tail_exists cut B
    (Hilbert16.Blueprint.Elimination.PacketRequest.nonempty M N L b').some
  exact ⟨points, h.recut inside points N₀ tail⟩

#print axioms RetestSelection.restrict
#print axioms MatchedRooms.recut
#print axioms MatchedRooms.recut_of_restriction

#print axioms recutRoom_core
#print axioms uniformDatumOn_restricted
#print axioms RetestAnchorFamily.restrict
#print axioms SelectedRetestHistory.of_restricted

end Hilbert16.CleanRoom.Refinement

namespace Hilbert16.CleanRoom.PrimitiveTable.Realized

open Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {L : PrimitiveTable model} {A : PrimitiveFlagMap model C} {word : List (Fin a)}
  {Tag : Type} {oldCore : PacketCore Tag F n b} (h : L.Realized A word oldCore)

/-- The cut of a realized occurrence restricts its chart packet: the free room of the cut keeps a tail of every target
sequence, and a request refined to the ordinary neighbourhood keeps its targets there.
Source: `03-separation.tex:92–94`; `04-calculus.tex:46–77,223–241`. -/
theorem _root_.Hilbert16.CleanRoom.PrimitiveTable.CutFreeTails.restriction
    {K₀ : PacketCore Tag F n b} {U : Set (Space n)} {W : Set (Space k)} (inside : Inside K₀ U W)
    (tails : PrimitiveTable.CutFreeTails K₀ W) :
    PacketRestriction K₀ (recut K₀ U W inside) := by
  refine ⟨rfl, rfl, rfl, rfl, inside.2.2.2, fun R => ?_⟩
  obtain ⟨Q, refines, inside⟩ :=
    Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood R U inside.1 inside.2.1
  refine ⟨Q, refines, fun A => ?_⟩
  filter_upwards [tails A] with q hq
  show A.point q ∈ productSet U W
  exact ⟨inside _ (A.ordinary_range q), hq⟩

/-- A realized occurrence restricts the chart packet on its two recorded domains. -/
theorem cut_restriction :
    PacketRestriction h.original (recut h.original h.cutOrdinary h.cutFree h.cutInside) :=
  PrimitiveTable.CutFreeTails.restriction h.cutInside h.cut_tails

#print axioms PrimitiveTable.CutFreeTails.restriction
#print axioms cut_restriction

end Hilbert16.CleanRoom.PrimitiveTable.Realized
