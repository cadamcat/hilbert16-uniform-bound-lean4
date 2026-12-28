import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ReplayInputs
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.TraceMaps
/-! # A replay on a realization keeps its anchors when the block is aligned

Let a continuation from `J` to `I'` be replayed on a realization `p` of `J`,
from `J₁` to `K`, with the comparison `out` at the end. When the end anchors of
the continuation, read at `J`, are the anchors of `J` at the readings, the
anchors of `K` read at `J₁` are anchors of `J₁`. Their retained coordinates agree: the maps of the
replay commute with the comparisons on the regime of the anchors of `K`. Their
added free coordinates agree because free inputs are read by position and the
replay keeps the added inputs at the anchors. Their added ordinary coordinates,
in front for a passive comparison, agree once the replay passes them on. A point
of a passive comparison is fixed by its projection and its added coordinates.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:254–262,383–401,598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A point of a passive comparison is fixed by its projection, its added
ordinary coordinates in front and its added free coordinates. -/
theorem Retention.point_eq_of_project_added {I D : Endpoint source} (p : Retention I D) (pass : p.Passive)
    {y z : Space (D.n + D.k)} (proj : p.project y = p.project z)
    (front : ∀ l : Fin D.n, l.val < D.n - I.n → y (Fin.castAdd D.k l) = z (Fin.castAdd D.k l))
    (free : ∀ j : Fin D.k, j ∉ range p.free → y (Fin.natAdd D.n j) = z (Fin.natAdd D.n j)) : y = z := by
  have le : I.n ≤ D.n := by
    have := Fintype.card_le_of_embedding p.ordinary
    simpa using this
  funext x
  refine Fin.addCases (fun j => ?_) (fun l => ?_) x
  · by_cases hj : j.val < D.n - I.n
    · exact front j hj
    · have lt : j.val - (D.n - I.n) < I.n := by omega
      have pos : p.ordinary ⟨j.val - (D.n - I.n), lt⟩ = j := by
        apply Fin.ext
        rw [pass.1 ⟨j.val - (D.n - I.n), lt⟩]
        show D.n - I.n + (j.val - (D.n - I.n)) = j.val
        omega
      have read := congrFun proj (Fin.castAdd I.k ⟨j.val - (D.n - I.n), lt⟩)
      simp only [Retention.project, Fin.append_left] at read
      rw [pos] at read
      exact read
  · by_cases hl : l ∈ range p.free
    · obtain ⟨l', rfl⟩ := hl
      have read := congrFun proj (Fin.natAdd I.n l')
      simp only [Retention.project, Fin.append_right] at read
      exact read
    · exact free l hl

/-- The anchors of the replay, read at the realization, have the retained
coordinates of the realization's anchors when the continuation is aligned at
the readings. -/
theorem Retention.replay_keeps_retained {J I' J₁ K : Endpoint source} (before : J.Earlier I')
    {p : Retention J J₁} {out : Retention I' K} {v w : ℕ → ℕ}
    (aligned : ∀ᶠ a in atTop, J.inputAt I' before (I'.anchors.point (v (w a))) =
      J.anchors.point (J.indexAt I' before (v (w a))))
    (hitsP : ∀ a, p.project (J₁.anchors.point a) = J.anchors.point (J.indexAt I' before (v a)))
    (hitsOut : ∀ a, out.project (K.anchors.point a) = I'.anchors.point (v (w a)))
    (g : J₁.Earlier K)
    (maps : out.AlongFree fun x => p.project (J₁.inputAt K g x) = J.inputAt I' before (out.project x)) :
    ∀ᶠ a in atTop, p.project (J₁.inputAt K g (K.anchors.point a)) = p.project (J₁.anchors.point (w a)) := by
  filter_upwards [maps K.anchors, aligned] with a near hal
  have admitted : out.FreeAdmitted (K.anchors.point a) := by
    unfold Retention.FreeAdmitted
    rw [hitsOut a]
    exact ((I'.field.core.real_domain_product _).mp (I'.anchors.admissible _)).2
  rw [(near admitted).self_of_nhds, hitsOut a, hitsP (w a)]
  exact hal

private theorem range_cast_heq {a b c d : ℕ} (f : Fin a ↪o Fin b) (g : Fin c ↪o Fin d) (h : HEq f g)
    (hac : a = c) (hbd : b = d) (j : Fin b) : j ∈ range f ↔ Fin.cast hbd j ∈ range g := by
  subst hac
  subst hbd
  cases eq_of_heq h
  simp

/-- The anchors of the replay, read at the realization, have the added free
coordinates of the realization's anchors. -/
theorem Retention.replay_keeps_added_free {J I' J₁ K : Endpoint source} (before : J.Earlier I')
    {p : Retention J J₁} {out : Retention I' K} {w : ℕ → ℕ} (same : out.sameInsertion p)
    (added : out.KeepsAddedAt J₁ w) (g : J₁.Earlier K) (a : ℕ) (j : Fin J₁.k) (hj : j ∉ range p.free) :
    J₁.inputAt K g (K.anchors.point a) (Fin.natAdd J₁.n j) = J₁.anchors.point (w a) (Fin.natAdd J₁.n j) := by
  obtain ⟨hk₁, _⟩ := Endpoint.inputAt_free g
  obtain ⟨hk₀, _⟩ := Endpoint.inputAt_free before
  let j' : Fin K.k := Fin.cast hk₁ j
  rw [Endpoint.inputAt_free_at g _ j j' rfl]
  have notIn : j' ∉ range out.free := fun mem =>
    hj ((range_cast_heq p.free out.free same.2.1 hk₀ hk₁ j).mpr mem)
  exact (added a).2.2 j' j rfl notIn

/-- The anchors of the replay, read at the realization, are the realization's
anchors when the continuation is aligned at the readings and the replay passes
on the added ordinary coordinates in front. -/
theorem Retention.replay_keeps_anchors {J I' J₁ K : Endpoint source} (before : J.Earlier I')
    {p : Retention J J₁} {out : Retention I' K} {v w : ℕ → ℕ}
    (aligned : ∀ᶠ a in atTop, J.inputAt I' before (I'.anchors.point (v (w a))) =
      J.anchors.point (J.indexAt I' before (v (w a))))
    (pass : p.Passive) (passOut : out.Passive) (same : out.sameInsertion p) (added : out.KeepsAddedAt J₁ w)
    (hitsP : ∀ a, p.project (J₁.anchors.point a) = J.anchors.point (J.indexAt I' before (v a)))
    (hitsOut : ∀ a, out.project (K.anchors.point a) = I'.anchors.point (v (w a)))
    (g : J₁.Earlier K)
    (maps : out.AlongFree fun x => p.project (J₁.inputAt K g x) = J.inputAt I' before (out.project x))
    (passFront : ∀ (x : Space (K.n + K.k)) (l : Fin J₁.n) (l' : Fin K.n), l'.val = l.val →
      l.val < J₁.n - J.n → J₁.inputAt K g x (Fin.castAdd J₁.k l) = x (Fin.castAdd K.k l')) :
    ∀ᶠ a in atTop, J₁.inputAt K g (K.anchors.point a) = J₁.anchors.point (w a) := by
  filter_upwards [Retention.replay_keeps_retained before aligned hitsP hitsOut g maps] with a proj
  refine p.point_eq_of_project_added pass proj (fun l hl => ?_)
    (Retention.replay_keeps_added_free before same added g a)
  have count : K.n - I'.n = J₁.n - J.n := same.2.2.2.symm
  have lt : l.val < K.n := by omega
  let l' : Fin K.n := ⟨l.val, lt⟩
  rw [passFront _ l l' rfl hl]
  have notIn : l' ∉ range out.ordinary := by
    rintro ⟨i, hi⟩
    have e := congrArg Fin.val hi
    rw [passOut.1 i] at e
    change K.n - I'.n + i.val = l.val at e
    omega
  exact (added a).2.1 l' l rfl notIn

/-- A replayed continuation on a passive comparison passes on the added
ordinary coordinates in front: every paired interchange fixes them. -/
theorem Retention.Trace.passFront {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (h : p.Trace r is js) :
    ∀ (new : D.Earlier D') (x : Space (D'.n + D'.k)) (l : Fin D.n) (l' : Fin D'.n), l'.val = l.val →
      l.val < D.n - E.n → D.inputAt D' new x (Fin.castAdd D.k l) = x (Fin.castAdd D'.k l') := by
  induction h with
  | nil p =>
    intro new x l l' hl _
    rw [Endpoint.inputAt_refl new]
    exact congrArg x (Fin.ext (by simp [hl]))
  | @cons E₀ D₀ E₁ D₁ E₂ D₂ p₀ q₀ r₀ i₀ j₀ is₀ js₀ actual passive record rest ih =>
    intro new x l l' hl small
    obtain ⟨_, n₂⟩ := rest.earlier
    have count := record.2.2.1.2.2.2
    have n₁ := record.2.1.earlier
    let l₁ : Fin D₁.n := ⟨l.val, by omega⟩
    have split := Endpoint.inputAt_trans n₁ n₂
    rw [show new = n₁.trans n₂ from rfl, split, Function.comp_apply,
      record.2.1.firstInputs (Retention.step_fixes record.1 passive) n₁ _ l l₁ rfl small]
    exact ih n₂ x l₁ l' hl (by show l.val < _; omega)
  | @selected E₀ D₀ D₁ E₂ D₂ p₀ q₀ r₀ l₀ is₀ js₀ actual passive same passive' slots maps rest ih =>
    intro new x l l' hl small
    obtain ⟨_, n₂⟩ := rest.earlier
    have count := same.2.2.2
    have n₁ := actual.earlier
    let l₁ : Fin D₁.n := ⟨l.val, by omega⟩
    have split := Endpoint.inputAt_trans n₁ n₂
    rw [show new = n₁.trans n₂ from rfl, split, Function.comp_apply,
      actual.firstInputs (fun _ _ _ e => by cases e) n₁ _ l l₁ rfl small]
    exact ih n₂ x l₁ l' hl (by show l.val < _; omega)

/-- A continuation replayed on an admitted passive realization, with a trace,
keeps the realization's anchors at its readings when the continuation is
aligned at them. -/
theorem Retention.Trace.keeps_anchors {J I' J₁ K : Endpoint source} {p : Retention J J₁} {out : Retention I' K}
    {is js : List Instruction} (trace : p.Trace out is js) (before : J.Earlier I') {v w : ℕ → ℕ}
    (aligned : ∀ᶠ a in atTop, J.inputAt I' before (I'.anchors.point (v (w a))) =
      J.anchors.point (J.indexAt I' before (v (w a))))
    (pass : p.Passive) (passOut : out.Passive) (same : out.sameInsertion p) (added : out.KeepsAddedAt J₁ w)
    (hitsP : ∀ a, p.project (J₁.anchors.point a) = J.anchors.point (J.indexAt I' before (v a)))
    (hitsOut : ∀ a, out.project (K.anchors.point a) = I'.anchors.point (v (w a))) (g : J₁.Earlier K) :
    ∀ᶠ a in atTop, J₁.inputAt K g (K.anchors.point a) = J₁.anchors.point (w a) :=
  Retention.replay_keeps_anchors before aligned pass passOut same added hitsP hitsOut g
    (trace.maps before g) (trace.passFront g)

#print axioms Retention.point_eq_of_project_added
#print axioms Retention.replay_keeps_retained
#print axioms Retention.replay_keeps_added_free
#print axioms Retention.replay_keeps_anchors
#print axioms Retention.Trace.passFront
#print axioms Retention.Trace.keeps_anchors

end Hilbert16.CleanRoom
