import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Affine
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.ReducedOn
import Hilbert16.SetCells.Reduced.Writing
/-!
# Writings with nonnegative exponent of the distance

Proposition 2 produces writings whose exponent of the distance to the center
is nonnegative (polynomial reductions in the sense of Lion–Rolin). This is
what distinguishes the two summands in the proof of Proposition 1.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- Writings with nonnegative distance exponent on finitely many sign-defined
sets covering `S`. -/
def ReducedOnNN (S : Set (Space (n + 1))) (h : Space (n + 1) → ℝ) : Prop :=
  ∃ (k : ℕ) (T : Fin k → Set (Space (n + 1))), (∀ l, RSet (R (n + 1)) (T l)) ∧
    (∀ z ∈ S, ∃ l, z ∈ T l) ∧ ∀ l, ∃ W : Writing (R n) (T l) h, 0 ≤ W.r

theorem ReducedOnNN.reducedOn {S : Set (Space (n + 1))} {h : Space (n + 1) → ℝ}
    (hS : ReducedOnNN S h) : ReducedOn S h := by
  obtain ⟨k, T, hT, hcov, hW⟩ := hS
  exact ⟨k, T, hT, hcov, fun l => ⟨(hW l).choose⟩⟩

theorem ReducedOnNN.mono {S S' : Set (Space (n + 1))} {h : Space (n + 1) → ℝ}
    (hS : ReducedOnNN S h) (hS' : S' ⊆ S) : ReducedOnNN S' h := by
  obtain ⟨k, T, hT, hcov, hW⟩ := hS
  exact ⟨k, T, hT, fun z hz => hcov z (hS' hz), hW⟩

theorem ReducedOnNN.congr {S : Set (Space (n + 1))} (hSr : RSet (R (n + 1)) S)
    {h h' : Space (n + 1) → ℝ} (hS : ReducedOnNN S h) (hT : ∀ z ∈ S, h z = h' z) :
    ReducedOnNN (n := n) S h' := by
  obtain ⟨k, T, hT', hcov, hW⟩ := hS
  refine ⟨k, fun l => T l ∩ S, fun l => (hT' l).inter hSr, fun z hz => ?_, fun l => ?_⟩
  · obtain ⟨l, hl⟩ := hcov z hz
    exact ⟨l, hl, hz⟩
  · obtain ⟨W, hW⟩ := hW l
    exact ⟨(W.restrict inter_subset_left).congr (fun z hz => hT z hz.2), hW⟩

theorem ReducedOnNN.of_cover {S : Set (Space (n + 1))} {h : Space (n + 1) → ℝ} {k : ℕ}
    (U : Fin k → Set (Space (n + 1))) (hcov : ∀ z ∈ S, ∃ i, z ∈ U i)
    (hU : ∀ i, ReducedOnNN (U i) h) : ReducedOnNN S h := by
  classical
  choose kk T hT hTcov hW using hU
  let e := Fintype.equivFin (Σ i, Fin (kk i))
  refine ⟨_, fun t => T (e.symm t).1 (e.symm t).2, fun t => hT _ _, fun z hz => ?_,
    fun t => hW _ _⟩
  obtain ⟨i, hi⟩ := hcov z hz
  obtain ⟨l, hl⟩ := hTcov i z hi
  refine ⟨e ⟨i, l⟩, ?_⟩
  show z ∈ T (e.symm (e ⟨i, l⟩)).1 (e.symm (e ⟨i, l⟩)).2
  rw [Equiv.symm_apply_apply]
  exact hl

theorem ReducedOnNN.of_writing {S : Set (Space (n + 1))} (hS : RSet (R (n + 1)) S)
    {h : Space (n + 1) → ℝ} (W : Writing (R n) S h) (hW : 0 ≤ W.r) : ReducedOnNN S h :=
  ⟨1, fun _ => S, fun _ => hS, fun _ hz => ⟨0, hz⟩, fun _ => ⟨W, hW⟩⟩

theorem ReducedOnNN.empty {h : Space (n + 1) → ℝ} : ReducedOnNN (∅ : Set (Space (n + 1))) h :=
  ⟨0, Fin.elim0, fun l => Fin.elim0 l, fun z hz => absurd hz (notMem_empty z),
    fun l => Fin.elim0 l⟩

/-- Multiplying a writing by a reduced function of the first coordinates. -/
def Writing.mulBase {P : (Space n → ℝ) → Prop} (hP : ReducedAlgebra P) {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : Writing P C f) {g : Space n → ℝ} (hg : P g) :
    Writing P C (fun z => g (Fin.init z) * f z) :=
  { W with
    A := fun x => g x * W.A x
    hA := hP.mul _ _ hg W.hA
    heq := fun z hz => by rw [W.heq z hz]; ring }

theorem ReducedOnNN.mul_base (hB : ReducedAlgebra (R n)) {S : Set (Space (n + 1))}
    {h : Space (n + 1) → ℝ} (hS : ReducedOnNN S h) {g : Space n → ℝ} (hg : R n g) :
    ReducedOnNN S (fun z => g (Fin.init z) * h z) := by
  obtain ⟨k, T, hT, hcov, hW⟩ := hS
  exact ⟨k, T, hT, hcov, fun l => ⟨(hW l).choose.mulBase hB hg, (hW l).choose_spec⟩⟩

theorem ReducedOnNN.comp_affMap (hB : ReducedAlgebra (R n)) {s t : Space n → ℝ}
    (hs : R n s) (ht : R n t) (ht0 : ∀ x, t x ≠ 0) {T : Set (Space (n + 1))}
    {h : Space (n + 1) → ℝ} (hh : ReducedOnNN T h) :
    ReducedOnNN (affMap s t ⁻¹' T) (fun z => h (affMap s t z)) := by
  obtain ⟨k, E, hE, hcov, hW⟩ := hh
  refine ⟨k, fun l => affMap s t ⁻¹' E l, fun l => rset_affMap_preimage hB hs ht ht0 (hE l),
    fun z hz => hcov _ hz, fun l => ⟨((hW l).choose).affPullback hB hs ht ht0, ?_⟩⟩
  show 0 ≤ (hW l).choose.r * 1
  rw [mul_one]
  exact (hW l).choose_spec

end Hilbert16.SetCells.Reduced
