import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedComparison
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableSlice
import Hilbert16.CleanRoom.Tools.RootFreezeClose
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
/-! # The comparison of the inputs at the selected hit, with a chosen set of
frozen inputs

The comparison of the inputs at a stage with a chosen family of the free inputs
of the base frozen at the anchors moves to the selected hit as the present one
does: the remaining steps move the anchor by a power of the scale and keep the
chosen free inputs, so the freeze at the hit is the freeze at the anchor. The
comparisons of a replay with the chosen family as frozen set then give the
comparison of the inputs at the selected hit with that family frozen.
Source: `05-elimination.tex:96–98,254–262,319–332,383–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E W O : Endpoint source} {k' d pw order accuracy : ℕ}

namespace Segment

variable (V : Segment X I E) (fr : Fin k' → Fin X.k)

/-- Points which agree on the chosen free inputs freeze alike. -/
theorem freezeAtSel_eq_of_slice (hk : I.k = W.k) {q q' : Space (W.n + W.k)}
    (h : ∀ j, q (Fin.natAdd W.n (Fin.cast hk (V.retention.free (fr j)))) =
      q' (Fin.natAdd W.n (Fin.cast hk (V.retention.free (fr j))))) :
    V.freezeAtSel fr W q = V.freezeAtSel fr W q' := by
  classical
  funext x i
  by_cases hi : ∃ j, i.val = W.n + (V.retention.free (fr j)).val
  · obtain ⟨j, hj⟩ := hi
    have eq : i = Fin.natAdd W.n (Fin.cast hk (V.retention.free (fr j))) := Fin.ext (by simp [hj])
    simp only [freezeAtSel, show ∃ j, i.val = W.n + (V.retention.free (fr j)).val from ⟨j, hj⟩, if_true]
    rw [eq]
    exact h j
  · simp [freezeAtSel, hi]

/-- The freeze of the chosen family is the freeze of the chosen positions. -/
theorem freezeAtSel_eq_freezeOn (hk : I.k = W.k) (q : Space (W.n + W.k)) :
    V.freezeAtSel fr W q = freezeOn W (fun j => Fin.cast hk (V.retention.free (fr j))) q := by
  classical
  funext x i
  have iff : (∃ j, i.val = W.n + (V.retention.free (fr j)).val) ↔
      ∃ j, i = Fin.natAdd W.n (Fin.cast hk (V.retention.free (fr j))) := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, Fin.ext (by simp [hj])⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, by simp⟩
  by_cases h : ∃ j, i.val = W.n + (V.retention.free (fr j)).val
  · simp only [freezeAtSel, freezeOn, h, iff.mp h, if_true]
  · have h' : ¬ ∃ j, i = Fin.natAdd W.n (Fin.cast hk (V.retention.free (fr j))) := fun g => h (iff.mpr g)
    simp only [freezeAtSel, freezeOn, h, h', if_false]

/-- A comparison at the anchors with the chosen family frozen moves to the
selected hit when the remaining steps move the anchor by a power of the scale
and keep the chosen free inputs. -/
theorem selected_comparison_sel (hk : I.k = W.k) (start : I.Earlier W) (tail : W.Earlier E)
    {ρ : ℕ → ℝ} {U : Set (Space (W.n + W.k))} {f g : Space (W.n + W.k) → Space d}
    (old : CloseOn W.anchors.point (ρ ∘ I.indexAt W start) pw order accuracy
      (fun a => V.freezeAtSel fr W (W.anchors.point a) ⁻¹' U)
      (fun a => f ∘ V.freezeAtSel fr W (W.anchors.point a))
      (fun a => g ∘ V.freezeAtSel fr W (W.anchors.point a)))
    (move : PowerMove (W.anchors.point ∘ W.indexAt E tail) (V.hitAt W tail) (V.hitScale ρ) pw)
    (fixed : ∀ᶠ i in atTop, V.hitAt W tail i ∈
      frozenSlice (fun j => Fin.cast hk (V.retention.free (fr j))) W.anchors.point (W.indexAt E tail i)) :
    CloseOn (V.hitAt W tail) (V.hitScale ρ) pw order accuracy
      (fun i => V.freezeAtSel fr W (V.hitAt W tail i) ⁻¹' U)
      (fun i => f ∘ V.freezeAtSel fr W (V.hitAt W tail i))
      (fun i => g ∘ V.freezeAtSel fr W (V.hitAt W tail i)) := by
  have clock : V.hitScale ρ = (ρ ∘ I.indexAt W start) ∘ W.indexAt E tail :=
    congrArg (fun s => ρ ∘ s) (Endpoint.indexAt_trans start tail)
  rw [clock] at move ⊢
  refine old.select_move (Endpoint.indexAt_strictMono tail).tendsto_atTop move ?_
  filter_upwards [fixed] with i hi
  rw [V.freezeAtSel_eq_of_slice fr hk hi]
  exact ⟨rfl, rfl, rfl⟩

end Segment

namespace LiftRequest

variable {e' r' l : ℕ} {Y J D U : Endpoint source} {C : Segment Y J D} {L : Layout C e' r'}
  (R : LiftRequest X I L)

/-- The comparisons of a replay with a chosen family of the free inputs of the
base as frozen set, with the rooms of its slice and the chosen free inputs kept
by the remaining steps, give the comparison of the inputs at the selected hit
with that family frozen. -/
theorem compareAtSel_of_inputsNear (V : Segment X I E) (fr : Fin k' → Fin X.k)
    {old : J.Earlier U} {new : I.Earlier W} {p : CommonInputs U W R.mode.fresh}
    {proj : CommonInputs J I 1} (retains : p.retains) (lower : ∀ i, (proj.ordinary i).val = i.val)
    {ρ : ℕ → ℝ} {budget o a : ℕ} (hk : I.k = W.k)
    (near : InputsNear old new p proj (fun j => Fin.cast hk (V.retention.free (fr j))) ρ pw budget)
    (roomW : RoomIn W.anchors.point (ρ ∘ I.indexAt W new) pw
      (frozenSlice (fun j => Fin.cast hk (V.retention.free (fr j))) W.anchors.point) W.field.core.realDomain)
    (roomU : RoomIn W.anchors.point (ρ ∘ I.indexAt W new) pw
      (frozenSlice (fun j => Fin.cast hk (V.retention.free (fr j))) W.anchors.point)
      (p.project ⁻¹' U.field.core.realDomain))
    (nonneg : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W new) i) (le : o + a ≤ budget)
    (hkO : I.k = O.k) (stable : O.StableThrough E (fun j => Fin.cast hkO (V.retention.free (fr j))) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) :
    R.compareAtSel fr V U W ρ pw o a := by
  have close := InputsNear.closeOn_freezeOn hk near roomW roomU nonneg le
  have eqF : ∀ i, freezeOn W (fun j => Fin.cast hk (V.retention.free (fr j))) (W.anchors.point i) =
      V.freezeAtSel fr W (W.anchors.point i) := fun i => (V.freezeAtSel_eq_freezeOn fr hk _).symm
  simp only [eqF] at close
  obtain ⟨dim, _⟩ := Endpoint.inputAt_free start
  have move := stable start tail dim
  have fixed : ∀ᶠ i in atTop, V.hitAt W tail i ∈
      frozenSlice (fun j => Fin.cast hk (V.retention.free (fr j))) W.anchors.point (W.indexAt E tail i) := by
    filter_upwards [move.2] with i hi j
    have e := hi j
    simp only [Fin.cast_cast] at e
    exact e
  refine ⟨old, new, tail, p, proj, retains, lower, ?_⟩
  exact V.selected_comparison_sel fr hk new tail
    (U := {x | x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain})
    (f := proj.project ∘ I.inputAt W new) (g := J.inputAt U old ∘ p.project) close move.1 fixed

end LiftRequest

/-- Stability of the whole family of free inputs gives stability of any chosen
family. -/
theorem Endpoint.StableThrough.select {r₀ : ℕ} {free : Fin r₀ → Fin O.k} {ρ : ℕ → ℝ}
    (stable : O.StableThrough E free ρ pw) (fr : Fin k' → Fin r₀) :
    O.StableThrough E (fun j => free (fr j)) ρ pw := by
  intro U start last hk
  obtain ⟨move, fixed⟩ := stable start last hk
  exact ⟨move, fixed.mono fun i hi j => hi (fr j)⟩

#print axioms Segment.freezeAtSel_eq_of_slice
#print axioms Segment.freezeAtSel_eq_freezeOn
#print axioms Segment.selected_comparison_sel
#print axioms LiftRequest.compareAtSel_of_inputsNear
#print axioms Endpoint.StableThrough.select

end Hilbert16.CleanRoom
