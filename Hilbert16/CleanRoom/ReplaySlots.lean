import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.StoreStep
/-! # The slot comparisons of the replay across a store

The replay compares every slot of the center chart, and the monomials
its later stores read, with slots of the lifted chart, on the frozen
power balls about the lifted anchors. A center store is replayed by its
lifted store. The old comparisons survive, with the anchors shifted past
the skipped ones, and the new slots are compared to an accuracy fixed by
the tree of operations of the store.
Source: `05-elimination.tex:254–300,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section Rooms

variable {n n' k k' k₀ : ℕ} {σ : Fin n → Fin n'} {τF : Fin k → Fin k'}

/-- A room about the selected anchors pulls back to the frozen balls about
the later anchors. -/
theorem RoomIn.to_select {a : ℕ → Space (n' + k')} {ρ : ℕ → ℝ} {power : ℕ}
    {a' : ℕ → Space (n + k)} (freeJ : Fin k₀ → Fin k) (freeW : Fin k₀ → Fin k')
    (hfree : ∀ j, τF (freeJ j) = freeW j) (anchor : ∀ᶠ i in atTop, select σ τF (a i) = a' i)
    {S : Set (Space (n + k))} (room : RoomIn a' ρ power (frozenSlice freeJ a') S) :
    RoomIn a ρ power (frozenSlice freeW a) (select σ τF ⁻¹' S) := by
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨c', hc', ev'⟩ :=
    MapsRegions.select_frozen (ρ := ρ) (power := power) freeJ freeW hfree anchor c hc
  exact ⟨c', hc', by
    filter_upwards [ev, ev'] with i hi hi' x hx
    exact hi (hi' x hx)⟩

/-- Rooms pass along any reindexing that tends to infinity. -/
theorem RoomIn.reindex {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ}
    {slice : ℕ → Set (Space N)} {S : Set (Space N)} (room : RoomIn a ρ power slice S)
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    RoomIn (a ∘ t) (ρ ∘ t) power (slice ∘ t) S := by
  obtain ⟨c, hc, ev⟩ := room
  exact ⟨c, hc, ht.eventually ev⟩

/-- Read through the selection, two functions that agree on an open set
agree near every point selected into it. -/
theorem select_eventuallyEq {S : Set (Space (n + k))} (hS : IsOpen S)
    {u v : Space (n + k) → ℝ} (huv : EqOn u v S) {x : Space (n' + k')}
    (hx : select σ τF x ∈ S) : (u ∘ select σ τF) =ᶠ[𝓝 x] (v ∘ select σ τF) := by
  filter_upwards [(hS.preimage (select σ τF).continuous).mem_nhds hx] with y hy
  exact huv hy

/-- Comparisons with a function read through the selection pass to any
function agreeing with it on an open set into which the balls are
selected. -/
theorem NearIn.select_congr {a : ℕ → Space (n' + k')} {ρ : ℕ → ℝ} {power order acc : ℕ}
    {slice : ℕ → Set (Space (n' + k'))} {S : Set (Space (n + k))} (hS : IsOpen S)
    {w : ℕ → Space (n' + k') → ℝ} {u v : Space (n + k) → ℝ} (huv : EqOn u v S)
    (near : NearIn a ρ power slice order acc w (fun _ => u ∘ select σ τF))
    (room : RoomIn a ρ power slice (select σ τF ⁻¹' S)) (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    NearIn a ρ power slice order acc w (fun _ => v ∘ select σ τF) := by
  obtain ⟨c, hc, ev⟩ := room
  refine NearIn.congr near ⟨c, hc, ?_⟩ nonneg
  filter_upwards [ev] with i hi x hx
  exact ⟨Filter.EventuallyEq.rfl, select_eventuallyEq hS huv (hi hx)⟩

/-- Growth of a function read through the selection passes to any
function agreeing with it on an open set into which the balls are
selected. -/
theorem GrowIn.select_congr {a : ℕ → Space (n' + k')} {ρ : ℕ → ℝ} {power order B : ℕ}
    {slice : ℕ → Set (Space (n' + k'))} {S : Set (Space (n + k))} (hS : IsOpen S)
    {u v : Space (n + k) → ℝ} (huv : EqOn u v S)
    (grow : GrowIn a ρ power slice order B (fun _ => u ∘ select σ τF))
    (room : RoomIn a ρ power slice (select σ τF ⁻¹' S)) (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    GrowIn a ρ power slice order B (fun _ => v ∘ select σ τF) := by
  obtain ⟨c, hc, ev⟩ := room
  refine GrowIn.congr grow ⟨c, hc, ?_⟩ nonneg
  filter_upwards [ev] with i hi x hx
  exact select_eventuallyEq hS huv (hi hx)

end Rooms

/-- The monomial of exponent `γ` of a packet field. -/
def monomialValue {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (Y : RealPacketField T F n b) (γ : Space m) : Space (n + k) → ℝ :=
  fun x => Real.exp (-(∑ j, γ j * Y.scale x j))

/-- The slot comparisons of the replay: every center slot and every
listed center monomial, read through the selection, is compared with a
lifted slot through the budget of orders and accuracies, and grows with
no loss; the lifted anchors select a subsequence of the center anchors;
the frozen balls lie in the lifted room and are selected into the center
room. -/
def SlotsIn {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {cU : Space NU}
    (YU : Fin (dU + 1) → RealPacketField TU GU NU cU) (BU : PacketRegimeWitness (YU 0).core)
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    (YW : Fin (dW + 1) → RealPacketField TW GW NW cW) (BW : PacketRegimeWitness (YW 0).core)
    (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW) {k₁ : ℕ} (freeW : Fin k₁ → Fin KW)
    (ρ : ℕ → ℝ) (s : ℕ → ℕ) (power budget : ℕ) {r : ℕ} (γs : Fin r → Space MU) : Prop :=
  ∃ (τB : Fin (dU + 1) → Fin (dW + 1)) (τM : Fin r → Fin (dW + 1)),
    Tendsto s atTop atTop ∧
    (∀ᶠ i in atTop, select σ τF (BW.point i) = BU.point (s i)) ∧
    RoomIn BW.point ρ power (frozenSlice freeW BW.point) (YW 0).core.realDomain ∧
    RoomIn BW.point ρ power (frozenSlice freeW BW.point) (select σ τF ⁻¹' (YU 0).core.realDomain) ∧
    (∀ o A, o + A ≤ budget → ∀ l,
      NearIn BW.point ρ power (frozenSlice freeW BW.point) o A (fun _ => (YW (τB l)).value)
        (fun _ => (YU l).value ∘ select σ τF) ∧
      GrowIn BW.point ρ power (frozenSlice freeW BW.point) o 0
        (fun _ => (YU l).value ∘ select σ τF)) ∧
    (∀ o A, o + A ≤ budget → ∀ t,
      NearIn BW.point ρ power (frozenSlice freeW BW.point) o A (fun _ => (YW (τM t)).value)
        (fun _ => monomialValue (YU 0) (γs t) ∘ select σ τF) ∧
      GrowIn BW.point ρ power (frozenSlice freeW BW.point) o 0
        (fun _ => monomialValue (YU 0) (γs t) ∘ select σ τF))

#print axioms RoomIn.to_select
#print axioms RoomIn.reindex
#print axioms NearIn.select_congr
#print axioms GrowIn.select_congr

end Hilbert16.CleanRoom
