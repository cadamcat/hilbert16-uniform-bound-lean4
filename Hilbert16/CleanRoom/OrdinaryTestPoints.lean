import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryVariation
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionPolynomial
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedSection
import Hilbert16.CleanRoom.TrackedRegime
/-! # Independent jets at ordinary variations

For each ordinary variation use its own current width. Free
values are fixed in the test points only. All derivatives act on
the full independent variables. Varying the test sequence gives
the estimates on an ordinary neighborhood.
Source: `05-elimination.tex:264–281,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy extra pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

theorem RoomIn.raise_power {M : ℕ} {a : ℕ → Space M} {w : ℕ → ℝ} {S : ℕ → Set (Space M)}
    {U : Set (Space M)} {q : ℕ} (room : RoomIn a w pw S U)
    (units : ∀ᶠ i in atTop, 0 ≤ w i ∧ w i ≤ 1) (le : pw ≤ q) :
    RoomIn a w q S U := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, units] with i hi hu x hx
  exact hi ⟨ball_subset_ball (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1 hu.2 le) hc.le)
    hx.1, hx.2⟩

theorem CommonInputs.ordinary_room_at (p : CommonInputs U E extra)
    {u : ℕ → Space (E.n + E.k)} {w : ℕ → ℝ} {s : ℕ → ℕ}
    (track : Tracks U.anchors.point U.b (p.project ∘ u) s)
    (inside : ∀ᶠ i in atTop, p.project (u i) ∈ U.field.core.realDomain)
    (units : ∀ᶠ i in atTop, 0 ≤ w i ∧ w i ≤ 1) :
    RoomIn u w pw (frozenSlice id u) (p.project ⁻¹' U.field.core.realDomain) := by
  obtain ⟨c, hc, ev⟩ := (U.ordinary_room_at track inside units).raise_power units (Nat.zero_le pw)
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev] with i hi x hx
  refine hi ⟨?_, ?_⟩
  · have le : dist (p.project x) (p.project (u i)) ≤ dist x (u i) := by
      refine (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
      rw [p.project_position, p.project_position]
      exact dist_le_pi_dist _ _ _
    exact le.trans_lt hx.1
  · intro j
    simp only [Function.comp_apply, id_eq, project, Fin.append_right]
    exact hx.2 (Fin.cast p.free.symm j)

namespace LiftRequest

def ordinaryInputJets (R : LiftRequest X I L) (h : I.Earlier E) (old : J.Earlier U)
    (p : CommonInputs U E R.mode.fresh) (proj : CommonInputs J I 1)
    (pw order accuracy : ℕ) : Prop :=
  ∀ (Z : Endpoint source) (tail : E.Earlier Z), tail.fixedFree →
    InputJetsAt old h p proj id (E.inputAt Z tail ∘ Z.anchors.point)
      (R.currentPower (h.trans tail)) pw order accuracy

def ordinaryJets (R : LiftRequest X I L) (h : I.Earlier E) (p : CommonInputs U E R.mode.fresh)
    (pw order accuracy loss : ℕ) (u : Space (U.n + U.k) → ℝ) (v : Space (E.n + E.k) → ℝ) : Prop :=
  ∀ (Z : Endpoint source) (tail : E.Earlier Z), tail.fixedFree →
    let a := E.inputAt Z tail ∘ Z.anchors.point
    let w := R.currentPower (h.trans tail)
    NearIn a w pw (frozenSlice id a) order accuracy (fun _ => v) (fun _ => u ∘ p.project) ∧
    GrowIn a w pw (frozenSlice id a) order loss (fun _ => u ∘ p.project)

theorem ordinaryInputJets.start (calculus : Packages.FormulaPacketClosure source)
    {h : I.Earlier E} {time : ℕ → ℕ} (equation : R.openingEquation h time)
    (p : CommonInputs J E R.mode.fresh) (proj : CommonInputs J I 1)
    (eq : ∀ x, proj.project (I.inputAt E h x) = p.project x) :
    R.ordinaryInputJets h (Or.inl rfl : J.Earlier J) p proj pw order accuracy := by
  intro Z tail _ j
  obtain ⟨_, pos, _⟩ := equation.current calculus tail
  have same : (fun x => proj.project (I.inputAt E h x) j) = fun x => p.project x j :=
    funext fun x => congrFun (eq x) _
  erw [Endpoint.inputAt_refl (Or.inl rfl : J.Earlier J), same]
  simp only [id_eq, p.project_position]
  exact NearIn.refl (fun _ _ =>
    (ContinuousLinearMap.proj (p.position j) : Space (E.n + E.k) →L[ℝ] ℝ).contDiff.contDiffAt)
    (pos.mono fun _ hi => hi.le)

#print axioms ordinaryInputJets.start

end LiftRequest

#print axioms RoomIn.raise_power
#print axioms CommonInputs.ordinary_room_at

end Hilbert16.CleanRoom
