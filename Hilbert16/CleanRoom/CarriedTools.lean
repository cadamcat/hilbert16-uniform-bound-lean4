import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.HistoryPullback
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.ReverseNearIn
/-! # Rooms and comparisons at carried centers

The images of the anchors under a coordinate map need not be anchors. The
cut balls about them still lie in a product room as soon as their ordinary
inputs tend to the base and their free inputs are those of anchors whose cut
balls lie in the room. A comparison about the images pulls back to the
anchors through a map with bounded derivatives that keeps the slices.
Source: `05-elimination.tex:96–98,233–262,319–332,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A room along an index tending to infinity. -/
theorem RoomIn.comp {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {pw : ℕ}
    {slice : ℕ → Set (Space N)} {U : Set (Space N)} (room : RoomIn a ρ pw slice U)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) : RoomIn (a ∘ σ) (ρ ∘ σ) pw (slice ∘ σ) U := by
  obtain ⟨c, hc, ev⟩ := room
  exact ⟨c, hc, hσ.eventually ev⟩

/-- A product room containing the frozen cut balls about some points contains
those about any points with the same free inputs whose ordinary inputs tend
to a point of the ordinary room. -/
theorem RoomIn.carried {n K k' : ℕ} {a q : ℕ → Space (n + K)} {ρ : ℕ → ℝ} {pw : ℕ}
    {free : Fin k' → Fin K} {U : Set (Space (n + K))} {Uo : Set (Space n)} {Uf : Set (Space K)}
    {c₀ : Space n}
    (prod : ∀ x, x ∈ U ↔ (fun j => x (Fin.castAdd K j)) ∈ Uo ∧ (fun i => x (Fin.natAdd n i)) ∈ Uf)
    (hUo : IsOpen Uo) (hc₀ : c₀ ∈ Uo) (room : RoomIn a ρ pw (frozenSlice free a) U)
    (same : ∀ᶠ i in atTop, ∀ l, q i (Fin.natAdd n l) = a i (Fin.natAdd n l))
    (conv : ∀ j, Tendsto (fun i => q i (Fin.castAdd K j)) atTop (𝓝 (c₀ j)))
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn q ρ pw (frozenSlice free q) U := by
  obtain ⟨c₁, hc₁, ev⟩ := room
  obtain ⟨r, hr, inBall⟩ := Metric.isOpen_iff.mp hUo c₀ hc₀
  refine ⟨min c₁ (r / 2), lt_min hc₁ (half_pos hr), ?_⟩
  have ord : ∀ᶠ i in atTop, ∀ j, dist (q i (Fin.castAdd K j)) (c₀ j) < r / 2 :=
    Filter.eventually_all.mpr fun j => (Metric.tendsto_nhds.mp (conv j)) (r / 2) (half_pos hr)
  filter_upwards [ev, same, ord, unit] with i hi hs ho hu x hx
  obtain ⟨hball, hslice⟩ := hx
  have s0 : 0 ≤ ρ i ^ pw := pow_nonneg hu.1 pw
  have s1 : ρ i ^ pw ≤ 1 := pow_le_one₀ hu.1 hu.2
  have d : dist x (q i) < min c₁ (r / 2) * ρ i ^ pw := hball
  have d₂ : dist x (q i) < r / 2 := by
    refine lt_of_lt_of_le d ?_
    calc min c₁ (r / 2) * ρ i ^ pw ≤ r / 2 * 1 :=
          mul_le_mul (min_le_right _ _) s1 s0 (by positivity)
      _ = r / 2 := mul_one _
  have hord : (fun j => x (Fin.castAdd K j)) ∈ Uo := by
    apply inBall
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    calc dist (x (Fin.castAdd K j)) (c₀ j)
        ≤ dist (x (Fin.castAdd K j)) (q i (Fin.castAdd K j)) +
            dist (q i (Fin.castAdd K j)) (c₀ j) := dist_triangle _ _ _
      _ < r / 2 + r / 2 :=
          add_lt_add_of_le_of_lt ((dist_le_pi_dist x (q i) _).trans d₂.le) (ho j)
      _ = r := by ring
  let x' : Space (n + K) :=
    Fin.append (fun j => a i (Fin.castAdd K j)) (fun l => x (Fin.natAdd n l))
  have hx' : x' ∈ region a ρ pw (frozenSlice free a) c₁ i := by
    refine ⟨?_, fun j => ?_⟩
    · show dist x' (a i) < c₁ * ρ i ^ pw
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le d (mul_le_mul_of_nonneg_right (min_le_left _ _) s0))
      refine (dist_pi_le_iff dist_nonneg).2 fun l => ?_
      refine Fin.addCases (fun j => ?_) (fun l => ?_) l
      · simp only [x', Fin.append_left, dist_self]
        exact dist_nonneg
      · simp only [x', Fin.append_right]
        rw [← hs l]
        exact dist_le_pi_dist x (q i) _
    · show x' (Fin.natAdd n (free j)) = a i (Fin.natAdd n (free j))
      simp only [x', Fin.append_right]
      rw [hslice j, hs]
  have mem := (prod x').mp (hi hx')
  refine (prod x).mpr ⟨hord, ?_⟩
  have e : (fun l => x' (Fin.natAdd n l)) = fun l => x (Fin.natAdd n l) :=
    funext fun l => by simp only [x', Fin.append_right]
  rw [← e]
  exact mem.2

/-- A comparison about the images of the anchors under a map with bounded
derivatives which keeps the slices pulls back to the anchors. -/
theorem NearIn.pullback_carried {N M : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ}
    {power power' order accuracy : ℕ} {slice : ℕ → Set (Space N)} {slice' : ℕ → Set (Space M)}
    {Φ : Space N → Space M} {f g : Space M → ℝ}
    (near : NearIn (fun i => Φ (a i)) ρ power' slice' order accuracy (fun _ => f) (fun _ => g))
    (grow : ∀ l, GrowDIn a ρ power slice order 0 (fun _ x => Φ x l))
    (one : 1 ≤ order) (convex : ∀ i, Convex ℝ (slice i))
    (anchorIn : ∀ᶠ i in atTop, a i ∈ slice i)
    (into : ∀ᶠ i in atTop, ∀ x ∈ slice i, Φ x ∈ slice' i)
    (le : power' ≤ power) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    NearIn a ρ power slice order accuracy (fun _ x => f (Φ x)) (fun _ x => g (Φ x)) := by
  have maps : MapsRegions a ρ power slice (fun i => Φ (a i)) power' slice' (fun _ x => Φ x) :=
    MapsRegions.of_growDIn one grow convex (anchorIn.mono fun _ h => ⟨h, rfl⟩) into le unit
  have pulled := NearIn.comp_right' near grow maps (by simp) unit
  simp only [Nat.mul_zero, Nat.sub_zero] at pulled
  exact pulled

/-- Points with the same lower and free inputs have the same transverse
center. -/
theorem transverseCenter_eq_of {n K : ℕ} {x y : Space ((n + 1) + K)}
    (lower : ∀ j : Fin n, x (Fin.castAdd K (Fin.castAdd 1 j)) = y (Fin.castAdd K (Fin.castAdd 1 j)))
    (free : ∀ i : Fin K, x (Fin.natAdd (n + 1) i) = y (Fin.natAdd (n + 1) i)) :
    transverseCenter (Fin.castAdd K (Fin.last n)) x =
      transverseCenter (Fin.castAdd K (Fin.last n)) y := by
  funext i
  simp only [transverseCenter]
  refine Fin.addCases (fun j => ?_) (fun l => ?_) i
  · induction j using Fin.lastCases with
    | last => simp only [Function.update_self]
    | cast j =>
      have ne : Fin.castAdd K (Fin.castSucc j) ≠ Fin.castAdd K (Fin.last n) := fun h =>
        (Fin.castSucc_lt_last j).ne (Fin.castAdd_injective _ _ h)
      rw [Function.update_of_ne ne, Function.update_of_ne ne]
      exact lower j
  · have ne : Fin.natAdd (n + 1) l ≠ Fin.castAdd K (Fin.last n) := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_last] at this
      omega
    rw [Function.update_of_ne ne, Function.update_of_ne ne]
    exact free l

#print axioms RoomIn.comp
#print axioms RoomIn.carried
#print axioms NearIn.pullback_carried
#print axioms transverseCenter_eq_of

end Hilbert16.CleanRoom
