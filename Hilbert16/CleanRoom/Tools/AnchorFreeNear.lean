import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AnchorFree
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Transport
/-! # Free inputs of the anchors along a calculation with corrections

Every step of a calculation other than a correction keeps the free inputs
of its anchors, and a correction moves them by its offset, which tends to
zero. So the free inputs of an earlier anchor at the mapped index differ
from those of the later anchor by a finite sum of offsets read along
cofinal selections, which tends to zero. With the ordinary inputs, which
converge to the base on both sides, the readings of the later anchors on
an earlier prefix differ from its anchors by a sequence tending to zero.
Source: `04-calculus.tex:95–127,1109–1135`, `05-elimination.tex:35–58,
138–155,256–262,387–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Position

/-- From every position, the earlier anchor at the mapped index has the free
inputs of the later anchor up to a sequence tending to zero. -/
def AnchorFreeNear {N K : ℕ} (ps : List (Position source (N + K))) (a : ℕ → Space (N + K)) : Prop :=
  ∀ (i : ℕ) (p : Position source (N + K)), ps[i]? = some p →
    ∃ hk : p.before.k = K, ∀ l : Fin K,
      Tendsto (fun t => p.before.anchors.point (p.index t) (Fin.natAdd p.before.n (Fin.cast hk.symm l)) -
        a t (Fin.natAdd N l)) atTop (𝓝 0)

theorem AnchorFreeNear.append {N K : ℕ} (E : Endpoint source) (hE : E.k = K)
    (kept : AnchorFreeNear (N := E.n) (K := E.k) E.path E.anchors.point)
    (i : Instruction) (f : Space (N + K) → Space (E.n + E.k)) (s : ℕ → ℕ)
    (hs : Tendsto s atTop atTop) (a' : ℕ → Space (N + K))
    (step : ∀ l : Fin K, Tendsto (fun t =>
      E.anchors.point (s t) (Fin.natAdd E.n (Fin.cast hE.symm l)) - a' t (Fin.natAdd N l)) atTop (𝓝 0)) :
    AnchorFreeNear (Position.append E E.path i f s) a' := by
  intro r p at_r
  have len : (Position.append E E.path i f s).length = E.path.length + 1 := by
    simp [Position.append]
  have lt : r < E.path.length + 1 := by
    rw [← len]
    exact (List.getElem?_eq_some_iff.mp at_r).choose
  have last : (Position.append E E.path i f s)[E.path.length]? = some ⟨E, i, f, s⟩ := by
    unfold Position.append
    rw [List.getElem?_append_right (by simp only [List.length_map, le_refl])]
    simp
  by_cases old : r < E.path.length
  · unfold Position.append at at_r
    rw [List.getElem?_append_left (by simpa only [List.length_map] using old),
      List.getElem?_map] at at_r
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp at_r
    obtain ⟨hk, eq⟩ := kept r q hq
    refine ⟨hk.trans hE, fun l => ?_⟩
    have e := (eq (Fin.cast hE.symm l)).comp hs
    have sum := e.add (step l)
    rw [zero_add] at sum
    refine sum.congr fun t => ?_
    simp only [Function.comp_apply, Fin.cast_cast]
    exact sub_add_sub_cancel _ _ _
  · have hr : r = E.path.length := by omega
    subst hr
    rw [last] at at_r
    obtain rfl := Option.some.inj at_r
    exact ⟨hE, step⟩

/-- A step which keeps the free inputs of the anchors exactly. -/
theorem AnchorFreeNear.append_eq {N K : ℕ} (E : Endpoint source) (hE : E.k = K)
    (kept : AnchorFreeNear (N := E.n) (K := E.k) E.path E.anchors.point)
    (i : Instruction) (f : Space (N + K) → Space (E.n + E.k)) (s : ℕ → ℕ)
    (hs : Tendsto s atTop atTop) (a' : ℕ → Space (N + K))
    (step : ∀ (t : ℕ) (l : Fin K),
      E.anchors.point (s t) (Fin.natAdd E.n (Fin.cast hE.symm l)) = a' t (Fin.natAdd N l)) :
    AnchorFreeNear (Position.append E E.path i f s) a' :=
  kept.append E hE i f s hs a' fun l =>
    tendsto_const_nhds.congr fun t => by rw [step t l, sub_self]

end Position

theorem StageChain.anchorFreeNear {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) : Position.AnchorFreeNear (N := n) (K := k) H.path B.point := by
  induction H with
  | start _ _ =>
    intro r p at_r
    simp [StageChain.path] at at_r
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact Position.AnchorFreeNear.append_eq (E := H.endpoint) rfl ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose) (tendsto_add_atTop_nat _) _
      (fun t l => rfl)
  | @move _ _ l _ _ _ Y B H M ok points ih =>
    refine Position.AnchorFreeNear.append_eq (N := l) (K := k) (E := H.endpoint) rfl ih M.instruction
      (M.input _) id tendsto_id _ (fun t j => ?_)
    rw [points.choose_spec, M.free_sample]
    rfl
  | @implicit _ _ _ _ b u Y B H idx r reg ok s hs along ih =>
    refine Position.AnchorFreeNear.append_eq (N := _) (K := k) (E := H.endpoint) rfl ih (.solve b u idx)
      ((Stage.solveWithRaws Y B idx r reg).get ok).input s hs.tendsto_atTop _ (fun t l => ?_)
    rw [along.choose_spec]
    simp only [eraseGraphState, Fin.append_right]
    all_goals rfl
  | @adjust _ nn _ _ Y B H offset small fixed ok ih =>
    refine Position.AnchorFreeNear.append (N := nn) (K := k) (E := H.endpoint) rfl ih .adjust id id
      tendsto_id _ (fun l => ?_)
    have c : Tendsto (fun t => offset t (Fin.natAdd nn l)) atTop (𝓝 0) :=
      ((continuous_apply (Fin.natAdd nn l)).tendsto (0 : Space (nn + k))).comp small
    have e := c.neg
    rw [neg_zero] at e
    refine e.congr fun t => ?_
    rw [ok.choose_spec]
    change -(offset t (Fin.natAdd nn l)) =
      B.point t (Fin.natAdd nn l) - (B.point t (Fin.natAdd nn l) + offset t (Fin.natAdd nn l))
    exact (sub_add_cancel_left _ _).symm
  | narrow H U W _ _ ih =>
    exact Position.AnchorFreeNear.append_eq (E := H.endpoint) rfl ih (.narrow U W) id id tendsto_id _
      (fun t l => rfl)
  | subsequence H s hs ih =>
    exact Position.AnchorFreeNear.append_eq (E := H.endpoint) rfl ih .select id s hs.tendsto_atTop _
      (fun t l => rfl)

namespace Endpoint

variable {T : Type} {m' k' n' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
  {P' : RealPacketField T F' n' b'} {A' : PacketRegimeWitness P'.core}
  {source' : RootCertificate P' A'}

theorem anchorFreeNear (E : Endpoint source') :
    Position.AnchorFreeNear (N := E.n) (K := E.k) E.path E.anchors.point :=
  E.history.chain.anchorFreeNear

/-- The anchors of an earlier prefix at the mapped indices have the free
inputs of the later anchors up to a sequence tending to zero. -/
theorem anchor_free_near {D E : Endpoint source'} (h : D.Earlier E) :
    ∃ hk : D.k = E.k, ∀ l : Fin E.k,
      Tendsto (fun t => D.anchors.point (D.indexAt E h t) (Fin.natAdd D.n (Fin.cast hk.symm l)) -
        E.anchors.point t (Fin.natAdd E.n l)) atTop (𝓝 0) := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · refine ⟨rfl, fun l => ?_⟩
    refine tendsto_const_nhds.congr fun t => ?_
    simp [indexAt]
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨hk, eq⟩ := E.anchorFreeNear i p hi
    refine ⟨hk, fun l => ?_⟩
    rw [indexAt_before hp]
    exact eq l

/-- `anchor_free_near` read from the earlier prefix. -/
theorem Earlier.anchor_free_near {D E : Endpoint source'} (h : D.Earlier E) :
    ∃ hk : D.k = E.k, ∀ l : Fin E.k,
      Tendsto (fun t => D.anchors.point (D.indexAt E h t) (Fin.natAdd D.n (Fin.cast hk.symm l)) -
        E.anchors.point t (Fin.natAdd E.n l)) atTop (𝓝 0) :=
  _root_.Hilbert16.CleanRoom.Endpoint.anchor_free_near h

/-- On an earlier prefix, the readings of the later anchors along a selection
on which they are a regime differ from the anchors at the mapped indices by a
sequence tending to zero. -/
theorem readings_sub_anchors_tendsto {D E : Endpoint source'} (h : D.Earlier E) {t : ℕ → ℕ}
    (ht : StrictMono t) (regime : RegimeAt D.field.core (D.inputAt E h ∘ E.anchors.point ∘ t)) :
    Tendsto (fun a => D.inputAt E h (E.anchors.point (t a)) - D.anchors.point (D.indexAt E h (t a)))
      atTop (𝓝 0) := by
  obtain ⟨W, hW⟩ := regime
  have late : Tendsto (D.indexAt E h ∘ t) atTop atTop :=
    ((indexAt_strictMono h).comp ht).tendsto_atTop
  obtain ⟨hk, keep⟩ := inputAt_free h
  obtain ⟨hk', near⟩ := anchor_free_near h
  refine tendsto_pi_nhds.mpr fun x => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) x
  · have r := (tendsto_pi_nhds.mp W.ordinary_converges) j
    rw [hW] at r
    have s := ((tendsto_pi_nhds.mp D.anchors.ordinary_converges) j).comp late
    have d := r.sub s
    rw [sub_self] at d
    simpa only [Function.comp_def, Pi.sub_apply, Pi.zero_apply] using d
  · let l : Fin E.k := Fin.cast hk j
    have hl : Fin.cast hk.symm l = j := by simp [l]
    have hl' : Fin.cast hk'.symm l = j := by simp [l]
    have e := ((near l).comp ht.tendsto_atTop).neg
    rw [neg_zero] at e
    refine e.congr fun a => ?_
    simp only [Function.comp_apply, Pi.sub_apply, neg_sub]
    rw [← hl, keep]

#print axioms StageChain.anchorFreeNear
#print axioms anchor_free_near
#print axioms Endpoint.Earlier.anchor_free_near
#print axioms readings_sub_anchors_tendsto
#print axioms common_pullback_regimes

end Endpoint

end Hilbert16.CleanRoom
