import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.BranchCenter
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FrozenProjection
import Hilbert16.CleanRoom.GraphInsert
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayTrackSteps
import Hilbert16.CleanRoom.SolveClose
import Hilbert16.CleanRoom.TrackedRegime
/-! # Tracking and close equations across a replayed solve

After a solve both charts erase the solved block and keep a subsequence of
their anchors. The erased lifted anchors track the erased center anchors
when the tracked indices factor through the center subsequence. On the
source side the lifted equations are read with the frozen free inputs of
an anchor: written on the source block followed by the solved block, this
reading is an affine map with linear part of norm at most one, and it
sends the point of the anchor to the anchor itself. So the comparisons of
the equation slots on the frozen balls give the closeness of the solved
equations on balls about the erased anchors and their solved blocks.
Source: `05-elimination.tex:319–332,475–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Tracking passes to the erased points after a solve, along subsequences
on both sides through which the tracked indices factor. -/
theorem Tracks.erase {n q k : ℕ} {A : ℕ → Space ((n + q) + k)} {b : Space n} {u : Space q}
    {t : ℕ → Space ((n + q) + k)} {s : ℕ → ℕ} (h : Tracks A (Fin.append b u) t s)
    (sc sw : ℕ → ℕ) (hsw : Tendsto sw atTop atTop) {s' : ℕ → ℕ} (hs' : Tendsto s' atTop atTop)
    (factor : ∀ᶠ a in atTop, s (sw a) = sc (s' a)) :
    Tracks (fun j => eraseGraphState (A (sc j))) b (fun a => eraseGraphState (t (sw a))) s' := by
  refine ⟨hs', ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro j
    have e := (tendsto_pi_nhds.1 (h.2.1.comp hsw)) (Fin.castAdd q j)
    simpa [eraseGraphState] using e
  · intro ε hε
    filter_upwards [hsw.eventually (h.2.2 ε hε), factor] with a h1 h2 i
    simpa only [eraseGraphState, Fin.append_right, h2] using h1 i

section FreezeLinear

variable {n k k₀ : ℕ} (free : Fin k₀ → Fin k)

/-- The linear part of the replacement of the frozen free inputs. -/
def freezeLin : Space (n + k) →L[ℝ] Space (n + k) :=
  ContinuousLinearMap.pi fun l =>
    if l ∈ frozenIndex (n := n) free then 0 else ContinuousLinearMap.proj l

theorem freezeTo_eq_lin (p x : Space (n + k)) :
    freezeTo free p x = freezeLin free x + freezeTo free p 0 := by
  funext l
  simp only [freezeTo, freezeLin, ContinuousLinearMap.pi_apply, Pi.add_apply]
  split_ifs <;> simp

theorem norm_freezeLin_le : ‖freezeLin (n := n) free‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun l => ?_
    simp only [freezeLin, ContinuousLinearMap.pi_apply]
    split_ifs
    · simp
    · exact norm_le_pi_norm z _

theorem freezeTo_self (p : Space (n + k)) : freezeTo free p p = p := by
  funext l
  simp only [freezeTo]
  split_ifs <;> rfl

end FreezeLinear

section Equations

variable {nW kW q k₁ : ℕ} (freeW : Fin k₁ → Fin kW)

/-- The solved equations read with the frozen free inputs of a source
point, written on the source block followed by the solved block. -/
def frozenGraph : Space ((nW + kW) + q) →L[ℝ] Space ((nW + q) + kW) :=
  (graphInsert nW kW q).comp (sourceAlong (freezeLin (n := nW) freeW))

theorem norm_frozenGraph_le : ‖frozenGraph (nW := nW) (q := q) freeW‖ ≤ 1 := by
  unfold frozenGraph
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ norm_graphInsert_le (norm_nonneg _)
      (norm_sourceAlong_le _ (norm_freezeLin_le freeW)))

theorem frozenGraph_add (α : Space (nW + kW)) (y : Space ((nW + kW) + q)) :
    frozenGraph freeW y + graphInsert nW kW q (Fin.append (freezeTo freeW α 0) 0) =
      realOrdinaryGraphInput (freezeTo freeW α (fun j => y (Fin.castAdd q j)))
        (fun j => y (Fin.natAdd (nW + kW) j)) := by
  have hy : y = Fin.append (fun j => y (Fin.castAdd q j)) (fun j => y (Fin.natAdd (nW + kW) j)) :=
    Fin.append_castAdd_natAdd.symm
  rw [frozenGraph, ContinuousLinearMap.comp_apply, ← map_add]
  conv_lhs => rw [hy]
  rw [along_append, graphInsert_append, ← freezeTo_eq_lin]

/-- The frozen graph reading lies in the frozen slice of the anchor whose
erased point is frozen. -/
theorem frozenGraph_mem {a : ℕ → Space ((nW + q) + kW)} {α : ℕ → Space (nW + kW)}
    {v : ℕ → Space q} (ha : ∀ i, realOrdinaryGraphInput (α i) (v i) = a i) (i : ℕ)
    (y : Space ((nW + kW) + q)) :
    frozenGraph freeW y + graphInsert nW kW q (Fin.append (freezeTo freeW (α i) 0) 0) ∈
      frozenSlice freeW a i := by
  intro j
  rw [frozenGraph_add, ← ha i]
  simp only [realOrdinaryGraphInput, packetFreeInput, Fin.append_right]
  exact freezeTo_frozen freeW (α i) _ j

/-- The frozen graph reading sends the erased anchor and its solved block
to the anchor. -/
theorem frozenGraph_anchor {a : ℕ → Space ((nW + q) + kW)} {α : ℕ → Space (nW + kW)}
    {v : ℕ → Space q} (ha : ∀ i, realOrdinaryGraphInput (α i) (v i) = a i) (i : ℕ) :
    frozenGraph freeW (Fin.append (α i) (v i)) +
      graphInsert nW kW q (Fin.append (freezeTo freeW (α i) 0) 0) = a i := by
  rw [frozenGraph_add]
  have e : (fun j => (Fin.append (α i) (v i) : Space ((nW + kW) + q)) (Fin.castAdd q j)) = α i :=
    funext fun j => Fin.append_left _ _ j
  have e' : (fun j => (Fin.append (α i) (v i) : Space ((nW + kW) + q)) (Fin.natAdd (nW + kW) j)) =
      v i := funext fun j => Fin.append_right _ _ j
  rw [e, e', freezeTo_self, ha i]

variable {ρ : ℕ → ℝ} {power : ℕ}

/-- Componentwise comparisons of equation slots on the frozen balls about
the anchors give the closeness of the equations read with the frozen free
inputs, on whole balls about the erased anchors and their solved blocks. -/
theorem equations_close_frozen {a : ℕ → Space ((nW + q) + kW)} {α : ℕ → Space (nW + kW)}
    {v : ℕ → Space q} (ha : ∀ i, realOrdinaryGraphInput (α i) (v i) = a i)
    {F G : Fin q → Space ((nW + q) + kW) → ℝ} {order T : ℕ}
    (leaves : ∀ l, NearIn a ρ power (frozenSlice freeW a) order T (fun _ => F l) (fun _ => G l))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∃ c' K : ℝ, 0 < c' ∧ 0 < K ∧ ∀ᶠ i in atTop,
      ∀ z ∈ ball (Fin.append (α i) (v i)) (c' * ρ i ^ power), ∀ j ≤ order,
        ‖iteratedFDeriv ℝ j (fun y =>
          (fun l => F l (frozenGraph freeW y +
            graphInsert nW kW q (Fin.append (freezeTo freeW (α i) 0) 0))) -
          (fun l => G l (frozenGraph freeW y +
            graphInsert nW kW q (Fin.append (freezeTo freeW (α i) 0) 0)))) z‖ ≤
          K * ρ i ^ T := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  have whole : ∀ l, NearIn a ρ power (fun _ => univ) order T
      (fun i y => (fun l => F l (freezeTo freeW (a i) y)) l)
      (fun i y => (fun l => G l (freezeTo freeW (a i) y)) l) :=
    fun l => NearIn.unfreeze freeW (leaves l) unit
  obtain ⟨c', K, hc', hK, ev⟩ := near_along_affine (frozenGraph freeW) (norm_frozenGraph_le freeW)
    (fun i => graphInsert nW kW q (Fin.append (freezeTo freeW (α i) 0) 0))
    (F := fun i y l => F l (freezeTo freeW (a i) y))
    (G := fun i y l => G l (freezeTo freeW (a i) y)) (A := a)
    (z₀ := fun i => Fin.append (α i) (v i)) (frozenGraph_anchor freeW ha) whole nonneg
  refine ⟨c', K, hc', hK, ?_⟩
  filter_upwards [ev] with i hi z hz j hj
  have e : ∀ y : Space ((nW + kW) + q),
      freezeTo freeW (a i) (frozenGraph freeW y +
        graphInsert nW kW q (Fin.append (freezeTo freeW (α i) 0) 0)) =
      frozenGraph freeW y + graphInsert nW kW q (Fin.append (freezeTo freeW (α i) 0) 0) :=
    fun y => freezeTo_of_mem freeW (frozenGraph_mem freeW ha i y)
  have h := hi z hz j hj
  simp only [e] at h
  exact h

end Equations

#print axioms Tracks.erase
#print axioms freezeTo_eq_lin
#print axioms norm_freezeLin_le
#print axioms norm_frozenGraph_le
#print axioms frozenGraph_mem
#print axioms frozenGraph_anchor
#print axioms equations_close_frozen

end Hilbert16.CleanRoom
