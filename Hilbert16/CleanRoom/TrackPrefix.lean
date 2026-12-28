import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackSolvedInput
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
import Hilbert16.CleanRoom.Transport
/-! # Corrected hits at every prefix

The final anchors are evaluated on each earlier chart by its actual
input map. The resulting points track the earlier anchors, even across
a regular solve or a correction moving extra free inputs. The tracked
indices are given by the index map of the same prefix.
Source: `05-elimination.tex:319–332,387–400,425–435,503–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Position

def Tracked {N : ℕ} (ps : List (Position source N)) (x : ℕ → Space N) (t : ℕ → ℕ) : Prop :=
  ∀ p ∈ ps, Tracks p.before.anchors.point p.before.b (p.input ∘ x) (p.index ∘ t)

theorem Tracked.append {N : ℕ} (E : Endpoint source) (i : Instruction)
    (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) (x : ℕ → Space N) (t : ℕ → ℕ)
    (step : Tracks E.anchors.point E.b (f ∘ x) (s ∘ t))
    (old : Tracked E.path (f ∘ x) (s ∘ t)) :
    Tracked (Position.append E E.path i f s) x t := by
  intro p hp
  rcases List.mem_append.mp hp with prev | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp prev
    exact old q hq
  · obtain rfl := List.mem_singleton.mp last
    exact step

end Position

/-- Tracking in the current room is preserved by all prefix maps. -/
theorem StageChain.tracked {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) (x : ℕ → Space (n + k)) (t : ℕ → ℕ)
    (h : Tracks B.point b x t) (inside : ∀ᶠ i in atTop, x i ∈ (Y 0).core.realDomain) :
    Position.Tracked H.path x t := by
  induction H generalizing t with
  | start O _ => intro p hp; simp [path] at hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    have step := Tracks.of_subsequence (a := B.point) (s := s)
      (tendsto_add_atTop_nat _) h
    exact Position.Tracked.append H.endpoint (.absorb f) id s x t step
      (ih x _ step (inside.mono fun _ hy => (Stage.store_restriction Y B f ok r can).real_subset hy))
  | @move _ _ _ _ _ _ Y B H M ok points ih =>
    rw [points.choose_spec] at h
    have step := Tracks.move_input M h
    exact Position.Tracked.append H.endpoint M.instruction (M.input k) id x t step
      (ih _ _ step (inside.mono fun _ hy => (M.actual Y ok 0 hy).1))
  | @implicit _ _ _ _ b u Y B H idx r reg ok s strict along ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    rw [along.choose_spec] at h
    have step := H.endpoint.history.tracks_solved_input J strict.tendsto_atTop h inside
    exact Position.Tracked.append H.endpoint (.solve b u idx) J.input s x t step
      (ih _ _ step (inside.mono fun _ hy => (J.actual 0 hy).1))
  | @adjust _ _ _ _ Y B H offset small fixed ok ih =>
    have diff : Tendsto (fun i => ok.choose.point i - B.point i) atTop (𝓝 0) := by
      simpa only [ok.choose_spec, add_sub_cancel_left] using small
    have step := (Tracks.adjust_iff diff B.ordinary_converges ok.choose.ordinary_converges).mp h
    exact Position.Tracked.append H.endpoint .adjust id id x t step (ih _ _ step inside)
  | narrow H U W hc _ ih =>
    exact Position.Tracked.append H.endpoint (.narrow U W) id id x t h
      (ih _ _ h (inside.mono fun _ hy => (hc.choose 0).2.2.2 hy))
  | @subsequence _ _ _ _ Y B H s strict ih =>
    have step := Tracks.of_subsequence (a := B.point) strict.tendsto_atTop h
    exact Position.Tracked.append H.endpoint .select id s x t step (ih _ _ step inside)

namespace Endpoint

variable {D E : Endpoint source}

/-- Read the corrected hits on any ancestor at the composite indices. -/
theorem Earlier.tracks (h : D.Earlier E) {x : ℕ → Space (E.n + E.k)} {t : ℕ → ℕ}
    (track : Tracks E.anchors.point E.b x t)
    (inside : ∀ᶠ i in atTop, x i ∈ E.field.core.realDomain) :
    Tracks D.anchors.point D.b (D.inputAt E h ∘ x) (D.indexAt E h ∘ t) := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · simpa [inputAt, indexAt] using track
  · rw [inputAt_before hp, indexAt_before hp]
    exact E.history.chain.tracked x t track inside p hp

theorem Earlier.tracks_anchors (h : D.Earlier E) :
    Tracks D.anchors.point D.b (D.inputAt E h ∘ E.anchors.point) (D.indexAt E h) :=
  h.tracks (t := id) (Tracks.self tendsto_id E.anchors.ordinary_converges)
    (Eventually.of_forall E.anchors.admissible)

end Endpoint

#print axioms StageChain.tracked
#print axioms Endpoint.Earlier.tracks
#print axioms Endpoint.Earlier.tracks_anchors

end Hilbert16.CleanRoom
