import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # Free inputs of the anchors along a calculation without adjustments

Every step of a calculation other than an adjustment keeps the free
inputs of its anchors: stores and cuts keep the points, subsequences
re-index them, moves and solves change only ordinary coordinates. So
when no adjustment follows an earlier prefix, its anchors at the mapped
indices have exactly the free inputs of the later anchors. The changes
of a segment other than an adjustment contain no adjustment instruction.
Source: `04-calculus.tex:95–127,1121–1135`, `05-elimination.tex:35–58,
138–155,256–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Position

/-- From every position followed by no adjustment, the earlier anchor at
the mapped index has the free inputs of the later anchor. -/
def AnchorFree {N K : ℕ} (ps : List (Position source (N + K))) (a : ℕ → Space (N + K)) : Prop :=
  ∀ (i : ℕ) (p : Position source (N + K)), ps[i]? = some p →
    (∀ (j : ℕ) (q : Position source (N + K)), i ≤ j → ps[j]? = some q →
      q.instruction ≠ .adjust) →
    ∃ hk : p.before.k = K, ∀ (t : ℕ) (l : Fin K),
      p.before.anchors.point (p.index t) (Fin.natAdd p.before.n (Fin.cast hk.symm l)) =
        a t (Fin.natAdd N l)

theorem AnchorFree.append {N K : ℕ} (E : Endpoint source) (hE : E.k = K)
    (kept : AnchorFree (N := E.n) (K := E.k) E.path E.anchors.point)
    (i : Instruction) (f : Space (N + K) → Space (E.n + E.k)) (s : ℕ → ℕ)
    (a' : ℕ → Space (N + K))
    (step : i ≠ .adjust → ∀ (t : ℕ) (l : Fin K),
      E.anchors.point (s t) (Fin.natAdd E.n (Fin.cast hE.symm l)) = a' t (Fin.natAdd N l)) :
    AnchorFree (Position.append E E.path i f s) a' := by
  intro r p at_r noAdj
  have len : (Position.append E E.path i f s).length = E.path.length + 1 := by
    simp [Position.append]
  have lt : r < E.path.length + 1 := by
    rw [← len]
    exact (List.getElem?_eq_some_iff.mp at_r).choose
  have last : (Position.append E E.path i f s)[E.path.length]? = some ⟨E, i, f, s⟩ := by
    unfold Position.append
    rw [List.getElem?_append_right (by simp only [List.length_map, le_refl])]
    simp
  have hi : i ≠ .adjust := noAdj _ _ (by omega) last
  by_cases old : r < E.path.length
  · unfold Position.append at at_r
    rw [List.getElem?_append_left (by simpa only [List.length_map] using old),
      List.getElem?_map] at at_r
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp at_r
    have noAdj' : ∀ (j : ℕ) (q' : Position source (E.n + E.k)), r ≤ j → E.path[j]? = some q' →
        q'.instruction ≠ .adjust := by
      intro j q' hj at_j
      have lt' : j < E.path.length := (List.getElem?_eq_some_iff.mp at_j).choose
      have at_j' : (Position.append E E.path i f s)[j]? =
          some ⟨q'.before, q'.instruction, q'.input ∘ f, q'.index ∘ s⟩ := by
        unfold Position.append
        rw [List.getElem?_append_left (by simpa only [List.length_map] using lt'),
          List.getElem?_map, at_j]
        rfl
      exact noAdj j _ hj at_j'
    obtain ⟨hk, eq⟩ := kept r q hq noAdj'
    refine ⟨hk.trans hE, fun t l => ?_⟩
    have e := eq (s t) (Fin.cast hE.symm l)
    simp only [Fin.cast_cast] at e
    exact e.trans (step hi t l)
  · have hr : r = E.path.length := by omega
    subst hr
    rw [last] at at_r
    obtain rfl := Option.some.inj at_r
    exact ⟨hE, step hi⟩

end Position

theorem StageChain.anchorFree {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) : Position.AnchorFree (N := n) (K := k) H.path B.point := by
  induction H with
  | start _ _ =>
    intro r p at_r
    simp [StageChain.path] at at_r
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact Position.AnchorFree.append (E := H.endpoint) rfl ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose) _ (fun _ t l => rfl)
  | @move _ _ l _ _ _ Y B H M ok points ih =>
    refine Position.AnchorFree.append (N := l) (K := k) (E := H.endpoint) rfl ih M.instruction
      (M.input _) id _ (fun _ t j => ?_)
    rw [points.choose_spec, M.free_sample]
    rfl
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ along ih =>
    refine Position.AnchorFree.append (N := _) (K := k) (E := H.endpoint) rfl ih (.solve b u idx)
      ((Stage.solveWithRaws Y B idx r reg).get ok).input s _ (fun _ t l => ?_)
    rw [along.choose_spec]
    simp only [eraseGraphState, Fin.append_right]
    all_goals rfl
  | adjust H _ _ _ _ ih =>
    exact Position.AnchorFree.append (E := H.endpoint) rfl ih .adjust id id _
      (fun h => absurd rfl h)
  | narrow H U W _ _ ih =>
    exact Position.AnchorFree.append (E := H.endpoint) rfl ih (.narrow U W) id id _
      (fun _ t l => rfl)
  | subsequence H s _ ih =>
    exact Position.AnchorFree.append (E := H.endpoint) rfl ih .select id s _
      (fun _ t l => rfl)

namespace Endpoint

theorem anchorFree (E : Endpoint source) :
    Position.AnchorFree (N := E.n) (K := E.k) E.path E.anchors.point :=
  E.history.chain.anchorFree

/-- Without an adjustment after an earlier prefix, its anchors at the
mapped indices have the free inputs of the later anchors. -/
theorem anchor_free_of {D E : Endpoint source} (h : D.Earlier E)
    (noAdj : ∀ i ∈ E.instructions.drop D.instructions.length, i ≠ Instruction.adjust) :
    ∃ hk : D.k = E.k, ∀ (t : ℕ) (l : Fin E.k),
      D.anchors.point (D.indexAt E h t) (Fin.natAdd D.n (Fin.cast hk.symm l)) =
        E.anchors.point t (Fin.natAdd E.n l) := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · refine ⟨rfl, fun t l => ?_⟩
    simp [indexAt]
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have ord := E.ordered i p hi
    have hlen : p.before.instructions.length = i := by
      simp only [Endpoint.instructions, List.length_map]
      exact ord
    have noAdj' : ∀ (j : ℕ) (q : Position source (E.n + E.k)), i ≤ j → E.path[j]? = some q →
        q.instruction ≠ .adjust := by
      intro j q hj at_j
      apply noAdj
      rw [hlen]
      apply List.mem_of_getElem? (i := j - i)
      simp only [List.getElem?_drop, Nat.add_sub_cancel' hj, Endpoint.instructions,
        List.getElem?_map, at_j, Option.map_some]
    obtain ⟨hk, eq⟩ := E.anchorFree i p hi noAdj'
    refine ⟨hk, fun t l => ?_⟩
    rw [indexAt_before hp]
    exact eq t l

end Endpoint

/-- A change other than an adjustment. -/
def Change.NotAdjust {m k : ℕ} : Change m k → Prop
  | .adjust => False
  | _ => True

theorem Change.instructions_ne_adjust {m k : ℕ} (c : Change m k) (hc : c.NotAdjust) :
    ∀ i ∈ c.instructions, i ≠ Instruction.adjust := by
  intro i hi
  rintro rfl
  cases c <;> simp [Change.NotAdjust, Change.instructions, Replacement.thickness,
    Replacement.regular, Replacement.withFresh, Replacement.system, Replacement.promotion]
    at hc hi

/-- If no change of a segment is an adjustment, the anchors at its start
have, at the mapped indices, the free inputs of its anchors. -/
theorem Segment.anchor_free {X I E : Endpoint source} (C : Segment X I E)
    (noAdj : ∀ c ∈ C.changes, c.NotAdjust) :
    ∃ hk : I.k = E.k, ∀ (t : ℕ) (l : Fin E.k),
      I.anchors.point (I.indexAt E C.earlier t) (Fin.natAdd I.n (Fin.cast hk.symm l)) =
        E.anchors.point t (Fin.natAdd E.n l) := by
  refine Endpoint.anchor_free_of C.earlier ?_
  rw [← C.expands, List.drop_left]
  intro i hi
  obtain ⟨c, hc, hic⟩ := List.mem_flatMap.mp hi
  exact Change.instructions_ne_adjust c (noAdj c hc) i hic

#print axioms Position.AnchorFree.append
#print axioms StageChain.anchorFree
#print axioms Endpoint.anchor_free_of
#print axioms Change.instructions_ne_adjust
#print axioms Segment.anchor_free

end Hilbert16.CleanRoom
