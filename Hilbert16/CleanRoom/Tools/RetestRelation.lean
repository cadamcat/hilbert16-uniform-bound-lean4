import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! The retest along one matching, with its slice, contains the retest statement over all matchings.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:385–400`. -/
set_option autoImplicit false
noncomputable section
namespace Hilbert16.CleanRoom
open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The corrected inputs of ONE earlier stage, on the clock `(v, t)`. -/
def correctedFor {E J : Endpoint source} (g : Retention E.first J) (v t : ℕ → ℕ) (C : Endpoint source) : Prop :=
  ∀ (start : E.first.Earlier C) (later : C.Earlier E), C.path.getLast?.map Position.instruction = some .adjust →
    ∃ y : ℕ → Space (J.n + J.k),
      (∀ a, g.project (y a) = E.first.inputAt C start (C.anchors.point (C.indexAt E later (v a)))) ∧
      (∀ a i, i ∉ range g.position → y a i = J.anchors.point (t a) i) ∧
      RegimeAt J.field.core y ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
        ∀ x, dist (J.field.ordinaryInput x) J.b < r →
          dist (J.field.freeInput x) (J.field.freeInput (y a)) < ε →
          x ∈ J.field.core.realDomain ∧ g.project x ∈ E.first.field.core.realDomain ∧
          J.input x = E.first.input (g.project x) ∧ g.matchesAt x

theorem correctedFor.thin {E J : Endpoint source} {g : Retention E.first J} {v t : ℕ → ℕ} {C : Endpoint source}
    (h : correctedFor g v t C) {w : ℕ → ℕ} (hw : StrictMono w) : correctedFor g (v ∘ w) (t ∘ w) C := by
  intro start later last
  obtain ⟨y, proj, added, regime, r, pos, near⟩ := h start later last
  refine ⟨y ∘ w, fun a => proj (w a), fun a => added (w a), ?_, r, pos, hw.tendsto_atTop.eventually near⟩
  obtain ⟨B, eq⟩ := regime
  exact ⟨reindex B w hw, by rw [← eq]; rfl⟩

def Matching {E J : Endpoint source} (u v : ℕ → ℕ) : Prop :=
  ∀ a, J.index (u a) = E.index (v a) ∧ ∀ i : Fin k,
    J.field.freeInput (J.anchors.point (u a)) (J.oldFree i) = E.field.freeInput (E.anchors.point (v a)) (E.oldFree i)

/-- One stage: the present premise thins the clock once. -/
theorem corrected_once {E J : Endpoint source} {g : Retention E.first J} (h : g.CorrectedInputsRetested (E := E))
    {u v : ℕ → ℕ} (hu : StrictMono u) (hv : StrictMono v) (same : Matching (E := E) (J := J) u v) (C : Endpoint source) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ correctedFor g (v ∘ w) (u ∘ w) C := by
  by_cases ask : ∃ (_ : E.first.Earlier C) (_ : C.Earlier E), C.path.getLast?.map Position.instruction = some .adjust
  · obtain ⟨start, later, last⟩ := ask
    obtain ⟨w, y, hw, proj, ord, free, regime, r, pos, near⟩ := h u v hu hv same C start later last
    refine ⟨w, hw, fun _ _ _ => ⟨y, proj, fun a i fresh => ?_, regime, r, pos, ?_⟩⟩
    · induction i using Fin.addCases with
      | left i => exact ord a i fun ⟨l, eq⟩ => fresh ⟨Fin.castAdd _ l, by simp [Retention.position, eq]⟩
      | right i => exact free a i fun ⟨l, eq⟩ => fresh ⟨Fin.natAdd _ l, by simp [Retention.position, eq]⟩
    · filter_upwards [near] with a ha
      obtain ⟨ε, pe, all⟩ := ha
      refine ⟨ε, pe, fun x ho hf => ?_⟩
      obtain ⟨one, two, three, scale, value⟩ := all x ho hf
      exact ⟨one, two, three, scale, value⟩
  · exact ⟨id, strictMono_id, fun start later last => (ask ⟨start, later, last⟩).elim⟩

/-- The history is finite, so one subsequence serves every earlier stage. -/
theorem corrected_all {E J : Endpoint source} {g : Retention E.first J} (h : g.CorrectedInputsRetested (E := E))
    (L : List (Endpoint source)) : ∀ {u v : ℕ → ℕ}, StrictMono u → StrictMono v → Matching (E := E) (J := J) u v →
    ∃ w : ℕ → ℕ, StrictMono w ∧ ∀ C ∈ L, correctedFor g (v ∘ w) (u ∘ w) C := by
  induction L with
  | nil => exact fun _ _ _ => ⟨id, strictMono_id, fun _ h => by cases h⟩
  | cons C L ih =>
    intro u v hu hv same
    obtain ⟨w, hw, first⟩ := corrected_once h hu hv same C
    obtain ⟨z, hz, rest⟩ := ih (hu.comp hw) (hv.comp hw) (fun a => same (w a))
    refine ⟨w ∘ z, hw.comp hz, fun D hD => ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD
    · exact first.thin hz
    · exact rest D hD

theorem correctedAt_of_all {E J : Endpoint source} {g : Retention E.first J} {v t : ℕ → ℕ}
    (h : ∀ C ∈ E :: E.path.map Position.before, correctedFor g v t C) : FloorPlan.correctedAt (V := E) g v t := by
  intro C start later last
  refine h C ?_ start later last
  rcases later with rfl | ⟨p, hp, rfl⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- The slice at the present free inputs of `E`, along one matching. -/
def SliceAlong {E J : Endpoint source} (g : Retention E.first J) (u v : ℕ → ℕ) : Prop :=
  ∀ᶠ a in atTop, ∀ x : Space J.k,
    (∀ (i : Fin E.first.k) (l : Fin E.k), i.val = l.val → x (g.free i) = E.field.freeInput (E.anchors.point (v a)) l) →
    (∀ i, i ∉ range g.free → |x i - J.field.freeInput (J.anchors.point (u a)) i| < 1) → x ∈ J.field.core.freeDomain

/-- CONDITION 1. `RetestAlong` with the slice along the matching contains the present statement. -/
theorem RetestAlong.determined {E J : Endpoint source} {g : Retention E.first J} (h : RetestAlong E J g) {sub : ℕ → ℕ}
    (slice : ∀ u v, StrictMono u → StrictMono v → Matching (E := E) (J := J) u v → SliceAlong g u v) :
    RetestFiniteRecipeDetermined E J g sub := by
  rintro ⟨prim, u, v, hu, hv, same⟩ corrected
  obtain ⟨w, hw, all⟩ := corrected_all corrected (E :: E.path.map Position.before) hu hv same
  obtain ⟨receipt, reached⟩ := h sub (u ∘ w) (v ∘ w) prim (hu.comp hw) (hv.comp hw) (fun a => (same (w a)).1)
    (correctedAt_of_all all) (fun a => 1 / ((a : ℝ) + 1)) (fun a => by positivity)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (by
      refine ⟨1, one_pos, 1, le_rfl, (slice _ _ (hu.comp hw) (hv.comp hw) fun a => same (w a)).mono
        fun a room x old near => room x old fun i fresh => (near i fresh).trans_le ?_⟩
      rw [one_mul, pow_one, div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine ⟨receipt, ?_⟩
  unfold Reached at reached ⊢
  obtain ⟨U, M, K, N, d, G, c, Z, D, H, first, p, anchors, _, _, ins, chron, _⟩ := reached
  exact ⟨U, M, K, N, d, G, c, Z, D, H, first, p, anchors, ins, chron⟩
end Hilbert16.CleanRoom
#print axioms Hilbert16.CleanRoom.RetestAlong.determined
