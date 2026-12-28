import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
/-! # Formulas on the old slots after a store -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {count count' n m k : ℕ}

/-- A formula re-indexed in its slots only is evaluated on the
re-indexed slots; on an open set where the scales agree it has the
same values, and hence the same derivatives. -/
theorem eval_map_eqOn (τ : Fin count → Fin count')
    {base : Fin count → Space (n + k) → ℝ} {base' : Fin count' → Space (n + k) → ℝ}
    {scale scale' : Space (n + k) → Space m} {S : Set (Space (n + k))} (hS : IsOpen S)
    (hbase : ∀ i, base' (τ i) = base i) (hscale : EqOn scale' scale S) :
    ∀ g : PacketFormula count n m k,
      EqOn (eval base' scale' (g.map τ id id id)) (eval base scale g) S
  | .base i => fun x _ => by simp only [map, eval, hbase]
  | .ordinary _ => fun _ _ => rfl
  | .const _ => fun _ _ => rfl
  | .monomial γ => fun x hx => by
      simp only [map, eval, id, hscale hx]
  | .add f g => fun x hx => by
      simp only [map, eval]
      rw [eval_map_eqOn τ hS hbase hscale f hx, eval_map_eqOn τ hS hbase hscale g hx]
  | .mul f g => fun x hx => by
      simp only [map, eval]
      rw [eval_map_eqOn τ hS hbase hscale f hx, eval_map_eqOn τ hS hbase hscale g hx]
  | .deriv j f => fun x hx => by
      simp only [map, eval, id]
      rw [((eval_map_eqOn τ hS hbase hscale f).eventuallyEq_of_mem (hS.mem_nhds hx)).fderiv_eq]
  | .freeDeriv j f => fun x hx => by
      simp only [map, eval, id]
      rw [((eval_map_eqOn τ hS hbase hscale f).eventuallyEq_of_mem (hS.mem_nhds hx)).fderiv_eq]
  | .analytic s G U args => fun x hx => by
      simp only [map, eval]
      congr 2
      funext i
      rw [eval_map_eqOn τ hS hbase hscale (args i) hx]

/-- Boundedness near the base passes to a tail of the anchors and to
any function agreeing with the old one on a room containing the
ordinary ball over the new anchors. -/
theorem BoundedNear.transfer {a a' : ℕ → Space (n + k)} {b : Space n}
    {v v' : Space (n + k) → ℝ} (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (tail : ∀ q, a' q = a (s q)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (room : ∀ q, ∀ t ∈ ball b r₀,
      v' (Fin.append t (fun j => a' q (Fin.natAdd n j))) =
        v (Fin.append t (fun j => a' q (Fin.natAdd n j))))
    (h : BoundedNear a b v) : BoundedNear a' b v' := by
  obtain ⟨r, M, hr, hM, bound⟩ := h
  refine ⟨min r r₀, M, lt_min hr hr₀, hM, ?_⟩
  filter_upwards [hs.eventually bound] with q hq t ht
  have ht' := mem_ball.mp ht
  rw [room q t (mem_ball.mpr (lt_of_lt_of_le ht' (min_le_right _ _))), tail q]
  exact hq t (mem_ball.mpr (lt_of_lt_of_le ht' (min_le_left _ _)))

/-- Admissibility of a formula passes to the same formula on
re-indexed slots, along a tail of the anchors lying in an open room on
which the slots and scales agree and which contains the ordinary ball
over each new anchor. -/
theorem Admissible.transfer (τ : Fin count → Fin count')
    {base : Fin count → Space (n + k) → ℝ} {base' : Fin count' → Space (n + k) → ℝ}
    {scale scale' : Space (n + k) → Space m} {S : Set (Space (n + k))} (hS : IsOpen S)
    (hbase : ∀ i, base' (τ i) = base i) (hscale : EqOn scale' scale S)
    {a a' : ℕ → Space (n + k)} {b : Space n} (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (tail : ∀ q, a' q = a (s q)) (inside : ∀ q, a' q ∈ S) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (room : ∀ q, ∀ t ∈ ball b r₀, Fin.append t (fun j => a' q (Fin.natAdd n j)) ∈ S) :
    ∀ g : PacketFormula count n m k, Admissible a b base scale g →
      Admissible a' b base' scale' (g.map τ id id id)
  | .base _, _ | .ordinary _, _ | .const _, _ | .monomial _, _ => trivial
  | .add f g, h => ⟨Admissible.transfer τ hS hbase hscale s hs tail inside hr₀ room f h.1,
      Admissible.transfer τ hS hbase hscale s hs tail inside hr₀ room g h.2⟩
  | .mul f g, h => ⟨Admissible.transfer τ hS hbase hscale s hs tail inside hr₀ room f h.1,
      Admissible.transfer τ hS hbase hscale s hs tail inside hr₀ room g h.2⟩
  | .deriv _ f, h => Admissible.transfer τ hS hbase hscale s hs tail inside hr₀ room f h
  | .freeDeriv _ f, h => Admissible.transfer τ hS hbase hscale s hs tail inside hr₀ room f h
  | .analytic _ G U args, h => by
      obtain ⟨op, hol, real, inputs, bounds, z, hz, lim⟩ := h
      have same := fun i => eval_map_eqOn τ hS hbase hscale (args i)
      refine ⟨op, hol, real,
        fun i => Admissible.transfer τ hS hbase hscale s hs tail inside hr₀ room (args i) (inputs i),
        fun i => BoundedNear.transfer s hs tail hr₀ (fun q t ht => same i (room q t ht)) (bounds i),
        z, hz, ?_⟩
      refine (lim.comp hs).congr (fun q => ?_)
      funext i
      simp only [Function.comp_apply]
      rw [← tail q, same i (inside q)]

end PacketFormula

namespace Stage

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core)
  (f : PacketFormula (d + 1) n m k) (ok : (f.interpret Y B).isSome)

theorem store_value_castSucc (h : canStore Y B f ok) (i : Fin (d + 1)) :
    (store Y B f ok h i.castSucc).value = (Y i).value := by
  change (stored Y B f ok i.castSucc).value = _
  rw [stored, Fin.snoc_castSucc]

theorem store_scale (h : canStore Y B f ok) :
    EqOn (store Y B f ok h 0).scale (Y 0).scale (store Y B f ok h 0).core.realDomain := by
  intro x hx
  have r := recutField_restriction (U := ((f.interpret Y B).get ok).core.ordinaryDomain)
    (W := ((f.interpret Y B).get ok).core.freeDomain) (stored Y B f ok 0)
    (h.choose 0) (h.choose_spec.complex 0)
  have eq : stored Y B f ok 0 = Y 0 := by
    change stored Y B f ok (0 : Fin (d + 1)).castSucc = _
    rw [stored, Fin.snoc_castSucc]
  rw [← eq]
  exact r.scale x hx

/-- The ordinary ball over every point of the room of a store lies
in that room. -/
theorem store_room (h : canStore Y B f ok) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ (store Y B f ok h 0).core.realDomain, ∀ t ∈ ball b r₀,
      Fin.append t (fun j => x (Fin.natAdd n j)) ∈ (store Y B f ok h 0).core.realDomain := by
  let K := (store Y B f ok h 0).core
  obtain ⟨r₀, hr₀, sub⟩ := Metric.isOpen_iff.mp K.ordinaryDomain_open b K.ordinary_contains
  refine ⟨r₀, hr₀, fun x hx t ht => ?_⟩
  rw [K.real_domain_product] at hx ⊢
  simp only [Fin.append_left, Fin.append_right]
  exact ⟨sub ht, hx.2⟩

end Stage

namespace StageHistory

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- After a store, a regular width of the old chart, read on the old
slots, is a regular width of the new chart.
Source: `05-elimination.tex:51–66,254–262,283–288`. -/
theorem width_regular_absorb (f : PacketFormula (d + 1) N M K) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (stored : Stage.canStore Y B f ok) (w : StageWidth H.endpoint)
    (hw : w.Regular H.endpoint) :
    (⟨w.exponent, w.strict, w.unit.map Fin.castSucc id id id⟩ :
      StageWidth (H.absorb f adm ok pos stored).endpoint).Regular
        (H.absorb f adm ok pos stored).endpoint := by
  obtain ⟨wf, bounded, C, hC, lim⟩ := hw
  let S := (Stage.store Y B f ok stored 0).core.realDomain
  have hS : IsOpen S := (Stage.store Y B f ok stored 0).core.realDomain_open
  have hbase : ∀ i, (Stage.store Y B f ok stored i.castSucc).value = (Y i).value :=
    Stage.store_value_castSucc Y B f ok stored
  have hscale := Stage.store_scale Y B f ok stored
  obtain ⟨r₀, hr₀, room⟩ := Stage.store_room Y B f ok stored
  let N₀ := (Stage.store_tail Y B f ok H.ready stored).choose
  have hs : Tendsto (fun q => q + N₀) atTop atTop := tendsto_add_atTop_nat N₀
  let a' := (Stage.storeAnchors Y B f ok H.ready stored).point
  have tail : ∀ q, a' q = B.point (q + N₀) := fun q => rfl
  have inside : ∀ q, a' q ∈ S := (Stage.storeAnchors Y B f ok H.ready stored).admissible
  have same := PacketFormula.eval_map_eqOn Fin.castSucc
    (base := fun i => (Y i).value)
    (base' := fun i => (Stage.store Y B f ok stored i).value) hS hbase hscale w.unit
  refine ⟨?_, ?_, C, hC, ?_⟩
  · exact PacketFormula.Admissible.transfer Fin.castSucc hS hbase hscale
      (fun q => q + N₀) hs tail inside hr₀ (fun q t ht => room _ (inside q) t ht) w.unit wf
  · exact PacketFormula.BoundedNear.transfer (fun q => q + N₀) hs tail hr₀
      (fun q t ht => same (room _ (inside q) t ht)) bounded
  · refine (lim.comp hs).congr (fun q => ?_)
    change (PacketFormula.value Y w.unit) (B.point (q + N₀)) =
      PacketFormula.value (Stage.store Y B f ok stored) (w.unit.map Fin.castSucc id id id) (a' q)
    rw [← tail q]
    exact (same (inside q)).symm

end StageHistory

#print axioms PacketFormula.eval_map_eqOn
#print axioms PacketFormula.BoundedNear.transfer
#print axioms PacketFormula.Admissible.transfer
#print axioms Stage.store_value_castSucc
#print axioms Stage.store_scale
#print axioms Stage.store_room
#print axioms StageHistory.width_regular_absorb

end Hilbert16.CleanRoom
