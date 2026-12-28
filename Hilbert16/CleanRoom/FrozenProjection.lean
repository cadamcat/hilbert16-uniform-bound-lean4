import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.RegionSelect
/-! # Comparisons on frozen balls read on whole balls

The replay compares slots on power balls about the anchors cut by the
frozen original free inputs. Replacing those inputs by the anchor's own
moves no point away from the anchor, puts every point in the cut ball and
fixes the cut ball pointwise. Its linear part only drops coordinates, so
comparisons and growth on the cut balls hold on the whole balls for the
functions read after the replacement. This lets a regular solve on the
cut balls be replayed on whole source balls.
Source: `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section Freeze

variable {n k k₀ : ℕ} (free : Fin k₀ → Fin k)

/-- The positions of the frozen free inputs. -/
def frozenIndex : Finset (Fin (n + k)) :=
  Finset.univ.image fun j => Fin.natAdd n (free j)

/-- The point with its frozen free inputs replaced by those of `p`. -/
def freezeTo (p x : Space (n + k)) : Space (n + k) :=
  fun l => if l ∈ frozenIndex (n := n) free then p l else x l

theorem natAdd_mem_frozenIndex (j : Fin k₀) :
    Fin.natAdd n (free j) ∈ frozenIndex (n := n) free :=
  Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩

theorem freezeTo_frozen (p x : Space (n + k)) (j : Fin k₀) :
    freezeTo free p x (Fin.natAdd n (free j)) = p (Fin.natAdd n (free j)) := by
  simp [freezeTo, natAdd_mem_frozenIndex free j]

/-- The replacement lands in the cut ball of `p`. -/
theorem freezeTo_mem {a : ℕ → Space (n + k)} (i : ℕ) (x : Space (n + k)) :
    freezeTo free (a i) x ∈ frozenSlice free a i := fun j => freezeTo_frozen free (a i) x j

/-- The replacement fixes the cut ball of `p`. -/
theorem freezeTo_of_mem {a : ℕ → Space (n + k)} {i : ℕ} {x : Space (n + k)}
    (hx : x ∈ frozenSlice free a i) : freezeTo free (a i) x = x := by
  funext l
  unfold freezeTo
  split_ifs with h
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (hx j).symm
  · rfl

/-- The replacement moves no point away from `p`. -/
theorem dist_freezeTo_le (p x : Space (n + k)) : dist (freezeTo free p x) p ≤ dist x p :=
  (dist_pi_le_iff dist_nonneg).2 fun l => by
    unfold freezeTo
    split_ifs
    · rw [dist_self]
      exact dist_nonneg
    · exact dist_le_pi_dist x p l

/-- Each coordinate of the replacement is a constant plus a coordinate
functional. -/
theorem freezeTo_apply_eq (p : Space (n + k)) (l : Fin (n + k)) :
    (fun x => freezeTo free p x l) = fun x =>
      (if l ∈ frozenIndex (n := n) free then p l else 0) +
        (if l ∈ frozenIndex (n := n) free then 0 else ContinuousLinearMap.proj l :
          Space (n + k) →L[ℝ] ℝ) x := by
  funext x
  unfold freezeTo
  split_ifs <;> simp

end Freeze

section Transfer

variable {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}

/-- A constant depending on the index plus a continuous linear functional
grows with no loss. -/
theorem GrowDIn.indexed_const_add_clm {order : ℕ} (v : ℕ → ℝ) (L : Space N →L[ℝ] ℝ) :
    GrowDIn a ρ power slice order 0 (fun i x => v i + L x) := by
  obtain ⟨c, K, hc, hK, ev⟩ := GrowDIn.of_clm (a := a) (ρ := ρ) (power := power)
    (slice := slice) (order := order) L
  refine ⟨c, K, hc, hK, ev.mono fun i hi x hx => ?_⟩
  obtain ⟨_, d⟩ := hi x hx
  refine ⟨contDiffAt_const.add L.contDiff.contDiffAt, fun j hj1 hj => ?_⟩
  have e := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (f := fun _ : Space N => v i)
    (g := fun y => L y) (x := x) contDiffAt_const L.contDiff.contDiffAt
  rw [iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, zero_add] at e
  change ‖iteratedFDeriv ℝ j ((fun _ : Space N => v i) + fun y => L y) x‖ * ρ i ^ 0 ≤ K
  rw [e]
  exact d j hj1 hj

end Transfer

section Unfreeze

variable {n k k₀ : ℕ} (free : Fin k₀ → Fin k) {a : ℕ → Space (n + k)} {ρ : ℕ → ℝ}
  {power : ℕ}

/-- Every coordinate of the replacement grows with no loss. -/
theorem GrowDIn.freezeTo_coord {slice : ℕ → Set (Space (n + k))} {order : ℕ} (l : Fin (n + k)) :
    GrowDIn a ρ power slice order 0 (fun i x => freezeTo free (a i) x l) := by
  have e : (fun (i : ℕ) (x : Space (n + k)) => freezeTo free (a i) x l) = fun i x =>
      (if l ∈ frozenIndex (n := n) free then a i l else 0) +
        (if l ∈ frozenIndex (n := n) free then 0 else ContinuousLinearMap.proj l :
          Space (n + k) →L[ℝ] ℝ) x := by
    funext i
    exact freezeTo_apply_eq free (a i) l
  rw [e]
  exact GrowDIn.indexed_const_add_clm _ _

/-- The replacement takes the whole balls about the anchors into the cut
balls. -/
theorem MapsRegions.of_freezeTo :
    MapsRegions a ρ power (fun _ => univ) a power (frozenSlice free a)
      (fun i => freezeTo free (a i)) := by
  intro c' hc'
  refine ⟨c', hc', Eventually.of_forall fun i x hx => ⟨?_, freezeTo_mem free i x⟩⟩
  rw [mem_ball]
  exact lt_of_le_of_lt (dist_freezeTo_le free (a i) x) (mem_ball.1 hx.1)

/-- Comparisons on the cut balls hold on the whole balls after the
replacement. -/
theorem NearIn.unfreeze {order A : ℕ} {f g : ℕ → Space (n + k) → ℝ}
    (h : NearIn a ρ power (frozenSlice free a) order A f g)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    NearIn a ρ power (fun _ => univ) order A (fun i x => f i (freezeTo free (a i) x))
      (fun i x => g i (freezeTo free (a i) x)) := by
  have e := NearIn.comp_right' (B := 0) h (fun l => GrowDIn.freezeTo_coord free l)
    (MapsRegions.of_freezeTo free) (by simp) unit
  simpa only [mul_zero, Nat.sub_zero] using e

/-- Growth with no loss on the cut balls holds on the whole balls after the
replacement. -/
theorem GrowIn.unfreeze {order : ℕ} {f : ℕ → Space (n + k) → ℝ}
    (h : GrowIn a ρ power (frozenSlice free a) order 0 f)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power (fun _ => univ) order 0 (fun i x => f i (freezeTo free (a i) x)) :=
  GrowIn.comp_right_d h (fun l => GrowDIn.freezeTo_coord free l) (MapsRegions.of_freezeTo free) unit

/-- On the cut balls the replacement changes nothing. -/
theorem freezeTo_eqOn (i : ℕ) (f : Space (n + k) → ℝ) :
    EqOn (fun x => f (freezeTo free (a i) x)) f (frozenSlice free a i) := fun x hx => by
  simp only [freezeTo_of_mem free hx]

end Unfreeze

#print axioms freezeTo_of_mem
#print axioms dist_freezeTo_le
#print axioms MapsRegions.of_freezeTo
#print axioms NearIn.unfreeze
#print axioms GrowIn.unfreeze

end Hilbert16.CleanRoom
