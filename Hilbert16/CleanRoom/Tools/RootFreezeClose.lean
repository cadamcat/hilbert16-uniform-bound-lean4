import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InputMove
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
/-! # Comparisons with only a chosen set of free inputs frozen

Freezing a chosen set of free inputs at the anchor's values is an affine
contraction onto the points whose chosen free inputs are those of the anchor.
So componentwise comparisons on that slice give a comparison of the frozen maps
on whole power balls, and the frozen image of a power ball lies in any room
containing the cut balls of the slice. Applied to the set of the original free
inputs alone, the comparison of the inputs at a stage holds at every value of
the added free scales near the anchor: the comparisons of the replay are drawn
with the frozen set as a parameter, and the free inputs of the two maps agree
exactly. Source: `05-elimination.tex:96–98,428–432,470–479,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

section freezeOn

variable (W : Endpoint source) {k' : ℕ} (free : Fin k' → Fin W.k)

open Classical in
/-- Freeze the chosen free inputs at the values of a point. -/
def freezeOn (q x : Space (W.n + W.k)) : Space (W.n + W.k) :=
  fun i => if ∃ j, i = Fin.natAdd W.n (free j) then q i else x i

open Classical in
/-- The linear part of the freeze. -/
def freezeOnLinear : Space (W.n + W.k) →L[ℝ] Space (W.n + W.k) :=
  ContinuousLinearMap.pi fun i =>
    if ∃ j, i = Fin.natAdd W.n (free j) then 0 else ContinuousLinearMap.proj i

variable {W free}

theorem freezeOn_affine (q x : Space (W.n + W.k)) :
    freezeOn W free q x = freezeOn W free q 0 + freezeOnLinear W free x := by
  classical
  funext i
  by_cases fixed : ∃ j, i = Fin.natAdd W.n (free j)
  · simp [freezeOn, freezeOnLinear, fixed]
  · simp [freezeOn, freezeOnLinear, fixed]

theorem freezeOn_mem (a : ℕ → Space (W.n + W.k)) (i : ℕ) (x : Space (W.n + W.k)) :
    freezeOn W free (a i) x ∈ frozenSlice free a i := by
  classical
  intro j
  have fixed : ∃ j', Fin.natAdd W.n (free j) = Fin.natAdd W.n (free j') := ⟨j, rfl⟩
  simp only [freezeOn, fixed, if_true]

theorem dist_freezeOn_le (q x : Space (W.n + W.k)) : dist (freezeOn W free q x) q ≤ dist x q := by
  classical
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  by_cases fixed : ∃ j, i = Fin.natAdd W.n (free j)
  · have e : freezeOn W free q x i = q i := by simp [freezeOn, fixed]
    rw [e, dist_self]
    exact dist_nonneg
  · have e : freezeOn W free q x i = x i := by simp [freezeOn, fixed]
    rw [e]
    exact dist_le_pi_dist x q i

theorem norm_freezeOnLinear_le : ‖freezeOnLinear W free‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
  by_cases fixed : ∃ j, i = Fin.natAdd W.n (free j)
  · have e : freezeOnLinear W free x i = 0 := by simp [freezeOnLinear, fixed]
    rw [e, norm_zero]
    exact norm_nonneg x
  · have e : freezeOnLinear W free x i = x i := by simp [freezeOnLinear, fixed]
    rw [e]
    exact norm_le_pi_norm x i

/-- Componentwise comparisons on the slice of the chosen free inputs give the
comparison of the maps with the chosen free inputs frozen, on whole balls. -/
theorem closeOn_freezeOn {p : ℕ} {ρ : ℕ → ℝ} {power order accuracy : ℕ}
    {f g : ℕ → Space (W.n + W.k) → Space p} {admitted : ℕ → Set (Space (W.n + W.k))}
    (near : ∀ l, NearIn W.anchors.point ρ power (frozenSlice free W.anchors.point) order accuracy
      (fun i x => f i x l) (fun i x => g i x l))
    (adm : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ i in atTop,
      ∀ x ∈ ball (W.anchors.point i) (c₀ * ρ i ^ power), x ∈ admitted i)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    CloseOn W.anchors.point ρ power order accuracy admitted
      (fun i x => f i (freezeOn W free (W.anchors.point i) x))
      (fun i x => g i (freezeOn W free (W.anchors.point i) x)) := by
  have ef : (fun i x => f i (freezeOn W free (W.anchors.point i) x)) =
      fun i x => f i (freezeOn W free (W.anchors.point i) 0 + freezeOnLinear W free x) := by
    funext i x
    rw [freezeOn_affine]
  have eg : (fun i x => g i (freezeOn W free (W.anchors.point i) x)) =
      fun i x => g i (freezeOn W free (W.anchors.point i) 0 + freezeOnLinear W free x) := by
    funext i x
    rw [freezeOn_affine]
  rw [ef, eg]
  refine closeOn_of_nearIn near (fun _ => norm_freezeOnLinear_le) (fun i x => ?_) adm nonneg
  rw [← freezeOn_affine]
  exact ⟨freezeOn_mem W.anchors.point i x, dist_freezeOn_le _ x⟩

/-- The frozen image of a power ball lies in a room containing the cut balls of
the slice of the chosen free inputs. -/
theorem freezeOn_ball_room {ρ : ℕ → ℝ} {power : ℕ} {U : ℕ → Set (Space (W.n + W.k))}
    (room : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      region W.anchors.point ρ power (frozenSlice free W.anchors.point) c i ⊆ U i) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (W.anchors.point i) (c₀ * ρ i ^ power),
      freezeOn W free (W.anchors.point i) x ∈ U i := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ev.mono fun i hi x hx => hi ⟨?_, freezeOn_mem W.anchors.point i x⟩⟩
  exact lt_of_le_of_lt (dist_freezeOn_le _ x) hx

end freezeOn

variable {m' n' k'' : ℕ} {I J U W : Endpoint source} {l k' : ℕ}

/-- The comparison of the inputs at a stage with only a chosen set of free
inputs frozen, from the componentwise comparisons on its slice and the rooms of
its slice: at every value of the other free inputs near the anchor. -/
theorem InputsNear.closeOn_freezeOn {old : J.Earlier U} {new : I.Earlier W} {p : CommonInputs U W l}
    {proj : CommonInputs J I 1} {fr : Fin k' → Fin W.k} {ρ : ℕ → ℝ} {pw budget o a : ℕ} (hk : I.k = W.k)
    (near : InputsNear old new p proj fr ρ pw budget)
    (roomW : RoomIn W.anchors.point (ρ ∘ I.indexAt W new) pw (frozenSlice fr W.anchors.point)
      W.field.core.realDomain)
    (roomU : RoomIn W.anchors.point (ρ ∘ I.indexAt W new) pw (frozenSlice fr W.anchors.point)
      (p.project ⁻¹' U.field.core.realDomain))
    (nonneg : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W new) i) (le : o + a ≤ budget) :
    CloseOn W.anchors.point (ρ ∘ I.indexAt W new) pw o a
      (fun i => {x | let y := freezeOn W fr (W.anchors.point i) x
                     y ∈ W.field.core.realDomain ∧ p.project y ∈ U.field.core.realDomain})
      (fun i x => proj.project (I.inputAt W new (freezeOn W fr (W.anchors.point i) x)))
      (fun i x => J.inputAt U old (p.project (freezeOn W fr (W.anchors.point i) x))) := by
  refine Hilbert16.CleanRoom.closeOn_freezeOn (f := fun _ x => proj.project (I.inputAt W new x))
    (g := fun _ x => J.inputAt U old (p.project x)) (fun j => ?_) ?_ nonneg
  · induction j using Fin.addCases with
    | left j => exact near o a le j
    | right j =>
      have hju := proj.free.symm.trans (hk.trans p.free)
      simp only [CommonInputs.project, Fin.append_right, new.read_free hk, old.read_free hju,
        Fin.cast_cast]
      exact NearIn.refl (fun _ _ =>
        (ContinuousLinearMap.proj _ : Space (W.n + W.k) →L[ℝ] ℝ).contDiff.contDiffAt) nonneg
  · obtain ⟨c, hc, ev⟩ := roomW.inter roomU nonneg
    obtain ⟨c₀, hc₀, ev₀⟩ := freezeOn_ball_room (free := fr) (ρ := ρ ∘ I.indexAt W new) (power := pw)
      (U := fun _ => W.field.core.realDomain ∩ p.project ⁻¹' U.field.core.realDomain) ⟨c, hc, ev⟩
    exact ⟨c₀, hc₀, ev₀.mono fun i hi x hx => hi x hx⟩

/-- One stage with only a chosen set of free inputs frozen: the opening
comparison, carried through one step of the replay by the present proof, gives
the comparison of the inputs at the next stage at every value of the other free
inputs near the anchor, once the cut balls of that slice lie in the rooms. -/
theorem InputsNear.one_stage_freezeOn {U' W' : Endpoint source} (new : I.Earlier W) (p : CommonInputs J W l)
    (proj : CommonInputs J I 1) (input : ∀ x, proj.project (I.inputAt W new x) = p.project x)
    (fr : Fin k' → Fin W.k) {ρ : ℕ → ℝ} {pw budget o a : ℕ}
    (hU : J.Earlier U') (hW : W.Earlier W') (after : CommonInputs U' W' l)
    (commute : ∀ x, p.project (W.inputAt W' hW x) = J.inputAt U' hU (after.project x))
    (kept : W.AnchorsKept W' hW) (fr' : Fin k' → Fin W'.k) (same : ∀ j, (fr j).val = (fr' j).val)
    (unit₀ : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt W new) i ∧ (ρ ∘ I.indexAt W new) i ≤ 1)
    (hk : I.k = W'.k)
    (roomW : RoomIn W'.anchors.point (ρ ∘ I.indexAt W' (new.trans hW)) pw (frozenSlice fr' W'.anchors.point)
      W'.field.core.realDomain)
    (roomU : RoomIn W'.anchors.point (ρ ∘ I.indexAt W' (new.trans hW)) pw (frozenSlice fr' W'.anchors.point)
      (after.project ⁻¹' U'.field.core.realDomain))
    (nonneg : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W' (new.trans hW)) i) (le : o + a ≤ budget) :
    CloseOn W'.anchors.point (ρ ∘ I.indexAt W' (new.trans hW)) pw o a
      (fun i => {x | let y := freezeOn W' fr' (W'.anchors.point i) x
                     y ∈ W'.field.core.realDomain ∧ after.project y ∈ U'.field.core.realDomain})
      (fun i x => proj.project (I.inputAt W' (new.trans hW) (freezeOn W' fr' (W'.anchors.point i) x)))
      (fun i x => J.inputAt U' (Endpoint.Earlier.trans (Or.inl rfl : J.Earlier J) hU)
        (after.project (freezeOn W' fr' (W'.anchors.point i) x))) := by
  have opening := InputsNear.opening new p proj input fr (unit₀.mono fun _ h => h.1.le) pw (budget + 1)
  have next := InputsNear.commute opening hU hW after commute kept fr' same unit₀ roomW
  exact InputsNear.closeOn_freezeOn hk next roomW roomU nonneg le

#print axioms freezeOn_affine
#print axioms freezeOn_mem
#print axioms dist_freezeOn_le
#print axioms norm_freezeOnLinear_le
#print axioms closeOn_freezeOn
#print axioms freezeOn_ball_room
#print axioms InputsNear.closeOn_freezeOn
#print axioms InputsNear.one_stage_freezeOn

end Hilbert16.CleanRoom
