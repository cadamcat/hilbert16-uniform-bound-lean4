import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.Blueprint.Elimination.FiniteFormulas.ReplayBasis
import Hilbert16.Blueprint.Elimination.FiniteFormulas.ReplayPacketAtom
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.SegmentTaylor
/-!
# Actual packet atoms in finite replay

Every named ambient derivative word inherits the bounds of the original
packet atom. Its finite reverse Taylor error is estimated on the retained
comparison region, including the whole segment to the transverse center.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {D : ℕ} {r : NumericalWidth}

/-- Every full jet of an ambient coordinate word is bounded by the full
jet of the original function at the same point, with the word length added
to the order. Source: `05-elimination.tex:270–282,307–312`. -/
theorem norm_iteratedFDeriv_ambientJet_le {f : Space D → ℝ} {x : Space D}
    (hf : AnalyticAt ℝ f x) (word : List (Fin D)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (ambientJet word f) x‖ ≤
      ‖iteratedFDeriv ℝ (j + word.length) f x‖ := by
  induction word generalizing j with
  | nil => simp [ambientJet]
  | cons i word ih =>
    have he : ‖(Pi.single i 1 : Space D)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro k
      by_cases hk : k = i <;> simp [hk]
    have hfd := (analyticAt_ambientJet hf word).fderiv
    calc
      _ ≤ ‖(Pi.single i 1 : Space D)‖ *
          ‖iteratedFDeriv ℝ j (fderiv ℝ (ambientJet word f)) x‖ :=
        norm_iteratedFDeriv_clm_apply_const (N := ⊤) hfd.contDiffAt (by simp)
      _ ≤ 1 * ‖iteratedFDeriv ℝ j (fderiv ℝ (ambientJet word f)) x‖ := by gcongr
      _ = ‖iteratedFDeriv ℝ (j + 1) (ambientJet word f) x‖ := by
        rw [one_mul, norm_iteratedFDeriv_fderiv]
      _ ≤ ‖iteratedFDeriv ℝ ((j + 1) + word.length) f x‖ := ih (j + 1)
      _ = ‖iteratedFDeriv ℝ (j + (i :: word).length) f x‖ := by
        rw [show (j + 1) + word.length = j + (i :: word).length by
          simp only [List.length_cons]
          omega]

/-- The actual transverse segment changes only the selected independent
coordinate, by its affine fraction. -/
theorem coordinateLine_update (slot : Fin D) (x : Space D) (t : ℝ) :
    coordinateLine slot x (-x slot) t =
      Function.update x slot ((1 - t) * x slot) := by
  ext i
  by_cases hi : i = slot
  · subst hi
    simp [coordinateLine, smul_eq_mul]
    ring
  · simp [coordinateLine, smul_eq_mul, hi]

/-- Segment retention uses the actual region supplied by the replay basis.
Source: `05-elimination.tex:295–305,500–517`. -/
theorem replay_segment_mem (B : ReplayBasis D r) (q : ℕ) (x : Space D)
    (hx : x ∈ B.region q) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    coordinateLine B.slot x (-x B.slot) t ∈ B.region q := by
  rw [coordinateLine_update]
  apply B.transverse_stable q x hx (1 - t)
  constructor <;> linarith [ht.1, ht.2]

/-- All actual ambient-word atom jets are bounded on the original replay
region. The original packet atom supplies the higher finite jet; no new
representative or smaller-dimensional graph is substituted.
Source: `05-elimination.tex:261–282,307–312`. -/
theorem replay_atom_word_jets (B : ReplayBasis D r) (i : Fin B.atomCount)
    (word : List (Fin D)) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, ∀ x ∈ B.region q,
      ‖iteratedFDeriv ℝ j (ambientJet word ((B.atom i).value q)) x‖ ≤ C := by
  obtain ⟨C, hC, hjet⟩ := B.atom_jets i (j + word.length)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hjet, B.atom_room i] with q hq hroom x hx
  exact (norm_iteratedFDeriv_ambientJet_le ((B.atom i).analytic q x (hroom hx)) word j).trans
    (hq x hx)

/-- Every actual ambient-word atom has the requested fixed-depth VALUE
error on the retained comparison region. Higher differentiated errors of
this finite formula are separate estimates.
Source: `05-elimination.tex:270–282,307–312,454–470`. -/
theorem replay_atom_word_error (B : ReplayBasis D r) (i : Fin B.atomCount)
    (word : List (Fin D)) (J : ℕ) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, ∀ x ∈ B.region q,
      |reverseTaylor B.slot J (ambientJet word ((B.atom i).value q)) x -
        ambientJet word ((B.atom i).value q) (transverseCenter B.slot x)| ≤
          C * r.value q ^ J := by
  obtain ⟨C, hC, hjet⟩ := replay_atom_word_jets B i word J
  let K : ℝ := C * B.transverseConstant ^ J / (Nat.factorial (J - 1) : ℝ)
  have hfactorial : 0 < (Nat.factorial (J - 1) : ℝ) := by positivity
  refine ⟨K, div_pos (mul_pos hC (pow_pos B.transverseConstant_positive J)) hfactorial, ?_⟩
  filter_upwards [hjet, B.atom_room i] with q hq hroom x hx
  have hsegment := replay_segment_mem B q x hx
  have h := reverseTaylor_error_on_segment B.slot J hJ C
    (fun t ht => analyticAt_ambientJet
      ((B.atom i).analytic q _ (hroom (hsegment t ht))) word)
    (fun t ht => hq _ (hsegment t ht))
  calc
    _ ≤ C * |x B.slot| ^ J / (Nat.factorial (J - 1) : ℝ) := h
    _ ≤ C * (B.transverseConstant * r.value q) ^ J / (Nat.factorial (J - 1) : ℝ) := by
      gcongr
      exact B.thickness q x hx
    _ = K * r.value q ^ J := by dsimp [K]; rw [mul_pow]; ring

#print axioms norm_iteratedFDeriv_ambientJet_le
#print axioms coordinateLine_update
#print axioms replay_segment_mem
#print axioms replay_atom_word_jets
#print axioms replay_atom_word_error

end Hilbert16.EliminationCharts
