import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedStartCutPositions
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.MovedCutsKept
import Hilbert16.CleanRoom.Tools.PlanRealization
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.SlicesOfCuts
/-! # The free slices of a retested history

A paired cut admits the preimage of the old cut near the new anchors.
A quiet cut admits the preimage of the room of its recorded first chart.
Both preimages preserve the free slices, since the retained coordinates
carry the original free family to the original free family.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:110–115,624–626`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D X : Endpoint source}

/-- A test of the free inputs that holds eventually on every regime holds in
each fixed free neighbourhood of the late anchors, within the free room. -/
theorem Endpoint.free_test_near_regimes (D : Endpoint source) {Q : Space D.k → Prop}
    (record : ∀ V : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop, Q (D.field.freeInput (V.point a)))
    (R : ℝ) :
    ∀ᶠ a in atTop, ∀ v ∈ D.field.core.freeDomain,
      dist v (D.field.freeInput (D.anchors.point a)) < R → Q v := by
  classical
  let bad (a : ℕ) (v : Space D.k) :=
    v ∈ D.field.core.freeDomain ∧ dist v (D.field.freeInput (D.anchors.point a)) < R ∧ ¬ Q v
  let v (a : ℕ) := if h : ∃ v, bad a v then h.choose else D.field.freeInput (D.anchors.point a)
  let z (a : ℕ) := Fin.append D.b (v a)
  have read (a : ℕ) : D.field.freeInput (z a) = v a := funext fun j => Fin.append_right _ _ j
  have ord (a : ℕ) : D.field.ordinaryInput (z a) = D.b := funext fun j => Fin.append_left _ _ j
  have inside (a : ℕ) : z a ∈ D.field.core.realDomain := by
    apply (D.field.core.real_domain_product _).mpr
    change D.field.ordinaryInput (z a) ∈ _ ∧ D.field.freeInput (z a) ∈ _
    rw [ord, read]
    refine ⟨D.field.core.ordinary_contains, ?_⟩
    unfold v
    split
    · exact ‹∃ v, bad a v›.choose_spec.1
    · exact ((D.field.core.real_domain_product _).mp (D.anchors.admissible a)).2
  have near (a : ℕ) (j : Fin D.k) :
      |z a (Fin.natAdd D.n j) - D.anchors.point a (Fin.natAdd D.n j)| ≤ max R 0 := by
    change |D.field.freeInput (z a) j - D.field.freeInput (D.anchors.point a) j| ≤ max R 0
    rw [read, ← Real.dist_eq]
    unfold v
    split
    · exact (dist_le_pi_dist _ _ _).trans
        ((‹∃ v, bad a v›.choose_spec.2.1).le.trans (le_max_left _ _))
    · rw [dist_self]
      exact le_max_right _ _
  have ev := D.eventually_near_regimes (Q := fun x => Q (D.field.freeInput x)) record
    (Eventually.of_forall inside) (tendsto_const_nhds.congr fun a => (ord a).symm)
    D.anchors (Eventually.of_forall near)
  filter_upwards [ev] with a ha w hw close
  by_contra hn
  have ex : ∃ v, bad a v := ⟨w, hw, close, hn⟩
  rw [read] at ha
  dsimp only [v] at ha
  rw [dif_pos ex] at ha
  exact ex.choose_spec.2.2 ha

namespace Retention

/-- A paired cut keeps the slices when the corresponding old cut does. -/
theorem CutTube.keepsSlices {g : Retention E D} {s : ℕ → ℕ} (same : g.SameStage s)
    {O : Set (Space E.n)} {W : Set (Space E.k)} {O' : Set (Space D.n)} {W' : Set (Space D.k)}
    (cut : g.CutTube (.narrow O W) (.narrow O' W'))
    (before : E.history.chain.cutsKeepSlices)
    (old : KeepsSlices E.oldFree E.field.core.freeDomain W
      (fun a => E.field.freeInput (E.anchors.point a))) :
    KeepsSlices D.oldFree D.field.core.freeDomain W' (fun a => D.field.freeInput (D.anchors.point a)) := by
  have hit : ∀ᶠ a in atTop, (D.field.freeInput (D.anchors.point a) ∘ g.free) =
      E.field.freeInput (E.anchors.point (s a)) := by
    filter_upwards [same.2.1] with a ha
    rw [← ha, freeInput_project]
    rfl
  obtain ⟨R, hR, oldCut⟩ := old
  obtain ⟨S, hS, slices⟩ := E.slices_of_cuts before
  have test := D.free_test_near_regimes
    (Q := fun v => v ∘ g.free ∈ E.field.core.freeDomain → v ∘ g.free ∈ W → v ∈ W')
    (fun V => by simpa only [FreeAdmitted, freeInput_project, Function.comp_def] using cut O W O' W' rfl rfl V) R
  refine ⟨min R S, lt_min hR hS, ?_⟩
  filter_upwards [same.1.tendsto_atTop.eventually oldCut, same.1.tendsto_atTop.eventually slices,
    test, hit] with a hcut hslice htest ha v hv
  have box : v ∘ g.free ∈ sliceBox E.oldFree (E.field.freeInput (E.anchors.point (s a))) (min R S) := by
    rw [← ha]
    refine ⟨(dist_pi_lt_iff (lt_min hR hS)).mpr fun j => ?_, fun i => ?_⟩
    · exact (dist_le_pi_dist _ _ (g.free j)).trans_lt hv.2.1
    · simpa only [Function.comp_apply, g.oldFree] using hv.2.2 i
  have inRoom := hslice (sliceBox_mono (min_le_right _ _) box)
  exact htest v hv.1 (hv.2.1.trans_le (min_le_left _ _)) inRoom
    (hcut ⟨inRoom, sliceBox_mono (min_le_left _ _) box⟩)

end Retention

/-- A quiet cut keeps the slices because its comparison reaches the slice room
of a first chart. -/
theorem QuietCut.keepsSlicesAt {N : ℕ} {y : Position source N} (record : QuietCut y) :
    y.before.KeepsSlicesAt y.instruction := by
  intro O W eq
  obtain ⟨M, g, t, ht, near, orig, recd⟩ := record O W eq
  let x (a : ℕ) := y.before.field.freeInput (y.before.anchors.point a)
  let u (a : ℕ) := M.first.field.freeInput (M.first.anchors.point (t a))
  have small : ∀ᶠ a in atTop, dist (x a ∘ g.free) (u a) < 1 / 2 := by
    filter_upwards [near.eventually (ball_mem_nhds 0 (half_pos one_pos))] with a ha
    simpa only [mem_ball, dist_zero_right, ← dist_eq_norm, Retention.freeInput_project, Function.comp_def, x, u] using ha
  have test := y.before.free_test_near_regimes
    (Q := fun v => v ∘ g.free ∈ M.first.field.core.freeDomain → v ∈ W)
    (fun V => by simpa only [Retention.FreeAdmitted, Retention.freeInput_project, Function.comp_def] using recd V) (1 / 2)
  have slice := M.firstSlice
  unfold Endpoint.FirstSlice at slice
  refine ⟨1 / 2, half_pos one_pos, ?_⟩
  filter_upwards [test, small, ht.tendsto_atTop.eventually slice, orig] with a htest hsmall hslice hroot v hv
  apply htest v hv.1 hv.2.1
  apply hslice
  · have d : dist (v ∘ g.free) (x a ∘ g.free) < 1 / 2 :=
      (dist_pi_lt_iff (half_pos one_pos)).mpr fun j => (dist_le_pi_dist v (x a) (g.free j)).trans_lt hv.2.1
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add d hsmall).trans_eq (add_halves 1))
  · intro j
    have old := hroot j
    rw [Retention.freeInput_project] at old
    change (v ∘ g.free) (M.first.oldFree j) = u a (M.first.oldFree j)
    calc v (g.free (M.first.oldFree j)) = x a (g.free (M.first.oldFree j)) := by rw [g.oldFree]; exact hv.2.2 j
      _ = u a (M.first.oldFree j) := old

namespace Retention

/-- A new cut is quiet or has a partner among the old operations. -/
theorem ClosedPairs.cut_partner {flag : StoreFlag} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} {xs : List (Position source (X.n + X.k))}
    {ys : List (Position source (D.n + D.k))} (pairs : ClosedPairs (flag := flag) p s front last xs ys strict)
    {y : Position source (D.n + D.k)} (mem : y ∈ ys)
    {O : Set (Space y.before.n)} {W : Set (Space y.before.k)} (eq : y.instruction = .narrow O W) :
    QuietCut y ∨
      ∃ (x : Position source (X.n + X.k)) (g : Retention x.before y.before) (t : ℕ → ℕ),
        x ∈ xs ∧ p.StepVia s x y g t := by
  induction ys generalizing xs front with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons z zs ih =>
    cases pairs with
    | pair g t _ _ _ _ step _ rest =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact .inr ⟨_, g, t, List.mem_cons_self .., step⟩
      · rcases ih rest tail with quiet | ⟨x, g, t, hx, step⟩
        · exact .inl quiet
        · exact .inr ⟨x, g, t, List.mem_cons_of_mem _ hx, step⟩
    | @quiet _ _ _ _ _ _ _ _ _ _ record _ _ _ rest =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact .inl record
      · exact ih rest tail
    | frontAdjust correction rest =>
      rcases List.mem_cons.mp mem with rfl | tail
      · rw [correction] at eq
        cases eq
      · exact ih rest tail

/-- The cuts in a closed start keep their slices when the old cuts do. -/
theorem Closed.cutsKeepSlices {flag : StoreFlag} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (closed : p.Closed (flag := flag) s strict)
    (old : X.history.chain.cutsKeepSlices) : D.history.chain.cutsKeepSlices := by
  cases closed with
  | unchanged => exact old
  | @stage X D p s _ _ pairs =>
    have earlier := D.atStep_earlier 0
    have empty : (D.atStep 0).path = [] :=
      List.eq_nil_of_length_eq_zero (D.atStep_path_length (Nat.zero_le _))
    apply earlier.cutsKeepSlices_after ((D.atStep 0).cutsKeepSlices_of_nil empty)
    intro j ins _ hi
    have hj : j < D.path.length := by simpa only [Endpoint.instructions, List.length_map] using (List.getElem?_eq_some_iff.mp hi).choose
    have e := (Option.some.inj ((D.instructions_get hj).symm.trans hi))
    subst ins
    rw [← D.path_before hj]
    intro O' W' eq
    rcases pairs.cut_partner (List.getElem_mem hj) eq with quiet | ⟨x, g, t, hx, step⟩
    · exact quiet.keepsSlicesAt O' W' eq
    · obtain ⟨O, W, narrow⟩ := step_narrow_left step.2.2.1 eq
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      have hiX := (List.getElem?_eq_some_iff.mp hi).choose
      rw [List.getElem?_eq_getElem hiX] at hi
      have eqX := Option.some.inj hi
      subst x
      have act := X.each_actual i _ (X.instructions_get hiX)
      have earlierNext := X.atStep_earlier (i+1)
      obtain ⟨before, kept⟩ := act.cutsKeepSlices_before (earlierNext.cutsKeepSlices_before old)
      rw [← X.path_before hiX] at before kept
      have cut := step.2.2.2.2.2.2.2
      rw [narrow, eq] at cut
      exact cut.keepsSlices step.1 before (kept O W narrow)
end Retention

#print axioms Endpoint.free_test_near_regimes
#print axioms Retention.CutTube.keepsSlices
#print axioms QuietCut.keepsSlicesAt
#print axioms Retention.ClosedPairs.cut_partner
#print axioms Retention.Closed.cutsKeepSlices

end Hilbert16.CleanRoom
