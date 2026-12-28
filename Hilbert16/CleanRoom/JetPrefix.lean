import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetNeighborhood
import Hilbert16.CleanRoom.JetSolution
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Transport
/-! # Derivatives of the input maps of a finite calculation

At a sequence tracking the final anchors every intermediate point
tracks its own chart anchors. The derivative estimates for ordinary
moves and solved graphs therefore compose in chronological order.
On every admitted cut power ball the positive-order derivatives of
the input maps are bounded without loss in the width.
Source: `05-elimination.tex:120–131,254–269,319–332,495–506,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

theorem JetsAlong.id {N : ℕ} (a : ℕ → Space N) (order : ℕ) : JetsAlong a order id :=
  JetsAlong.pi fun j => JetsAlong.clm (ContinuousLinearMap.proj j)

theorem Move.jetsAlong {l : ℕ} {c : Space l} (M : Move b c) (x : ℕ → Space (l + k)) (order : ℕ) :
    JetsAlong x order (M.input k) := by
  cases M with
  | affine b c L =>
    exact JetsAlong.affine (ordinaryBlockLinear k L.toContinuousLinearMap) (Fin.append (b - L c) 0)
  | @passive n q b r v hv =>
    refine JetsAlong.pi fun j => ?_
    exact JetsAlong.clm ((ContinuousLinearMap.proj j).comp (passiveInputProjection n q k))
  | «section» n =>
    refine JetsAlong.pi fun j => ?_
    induction j using Fin.addCases with
    | left i =>
      induction i using Fin.lastCases with
      | last =>
        simp only [input, insert, Fin.append_left, Fin.snoc_last]
        exact JetsAlong.clm (0 : Space _ →L[ℝ] ℝ)
      | cast i =>
        simp only [input, insert, Fin.append_left, Fin.snoc_castSucc]
        exact JetsAlong.clm (ContinuousLinearMap.proj _)
    | right i =>
      simp only [input, insert, Fin.append_right]
      exact JetsAlong.clm (ContinuousLinearMap.proj _)

namespace Endpoint

variable {D E : Endpoint source}

/-- Derivatives along an arbitrary tracking sequence for each earlier
position of the same history. -/
def PrefixJets (E : Endpoint source) : Prop :=
  ∀ (x : ℕ → Space (E.n + E.k)) (s : ℕ → ℕ), Tracks E.anchors.point E.b x s →
    (∀ᶠ i in atTop, x i ∈ E.field.core.realDomain) → ∀ order, ∀ p ∈ E.path,
      JetsAlong x order p.input

theorem PrefixJets.append (old : D.PrefixJets) (i : Instruction)
    (f : Space (E.n + E.k) → Space (D.n + D.k)) (s : ℕ → ℕ)
    (path : E.path = Position.append D D.path i f s)
    (step : ∀ (x : ℕ → Space (E.n + E.k)) (t : ℕ → ℕ), Tracks E.anchors.point E.b x t →
      (∀ᶠ i in atTop, x i ∈ E.field.core.realDomain) → ∀ order, JetsAlong x order f) :
    E.PrefixJets := by
  intro x t h inside order p hp
  obtain ⟨prior, map, idx⟩ := at_last_step path
  have tr := prior.tracks h inside
  rw [map, idx] at tr
  have room : ∀ᶠ i in atTop, (f ∘ x) i ∈ D.field.core.realDomain := by
    rw [← map]
    exact inside.mono fun _ hy => prior.inside _ hy
  have last := step x t h inside order
  rw [path] at hp
  rcases List.mem_append.mp hp with prev | endpos
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp prev
    exact (old _ _ tr room order q hq).comp last
  · obtain rfl := List.mem_singleton.mp endpos
    exact last

end Endpoint

theorem StageChain.prefixJets {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) : H.endpoint.PrefixJets := by
  induction H with
  | start O _ => intro _ _ _ _ _ p hp; exact False.elim (List.not_mem_nil hp)
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact ih.append (.absorb f) id (fun a => a + (Stage.store_tail Y B f ok r can).choose) rfl
      (fun x _ _ _ order => JetsAlong.id x order)
  | move H M _ _ ih =>
    exact ih.append M.instruction (M.input k) id rfl (fun x _ _ _ order => M.jetsAlong x order)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s strict along ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    refine ih.append (.solve b u idx) J.input s rfl fun x t h inside order => ?_
    refine H.endpoint.history.solution_jets_along J strict.tendsto_atTop (t := t) ?_ inside order
    have selected : Tracks along.choose.point b x t := h
    rw [along.choose_spec] at selected
    exact selected
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl (fun x _ _ _ order => JetsAlong.id x order)
  | narrow H U W _ _ ih =>
    exact ih.append (.narrow U W) id id rfl (fun x _ _ _ order => JetsAlong.id x order)
  | subsequence H s _ ih =>
    exact ih.append .select id s rfl (fun x _ _ _ order => JetsAlong.id x order)

namespace Endpoint

variable {D E : Endpoint source}

theorem Earlier.jets_along (h : D.Earlier E)
    {x : ℕ → Space (E.n + E.k)} {s : ℕ → ℕ} (tr : Tracks E.anchors.point E.b x s)
    (room : ∀ᶠ i in atTop, x i ∈ E.field.core.realDomain) (order : ℕ) :
    JetsAlong x order (D.inputAt E h) := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · simpa [inputAt] using JetsAlong.id x order
  · rw [inputAt_before hp]
    exact E.history.chain.prefixJets _ _ tr room order p hp

/-- All input derivatives of positive order have zero growth loss on
the admitted balls of the final chart. -/
theorem Earlier.growDIn (h : D.Earlier E)
    {ρ : ℕ → ℝ} {pw : ℕ} {slice : ℕ → Set (Space (E.n + E.k))}
    (room : RoomIn E.anchors.point ρ pw slice E.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) (order : ℕ) (l : Fin (D.n + D.k)) :
    GrowDIn E.anchors.point ρ pw slice order 0 (fun _ x => D.inputAt E h x l) :=
  growDIn_of_tracking E.anchors.ordinary_converges
    (fun _ _ tr dom => (h.jets_along tr dom order).apply l) room unit

end Endpoint

#print axioms Move.jetsAlong
#print axioms StageChain.prefixJets
#print axioms Endpoint.Earlier.jets_along
#print axioms Endpoint.Earlier.growDIn

end Hilbert16.CleanRoom
