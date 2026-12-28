import Hilbert16.Blueprint.Elimination.FiniteFormulas.ReplayBasis
import Hilbert16.Blueprint.Elimination.FiniteFormulas.ReplayPacketAtom
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.ReplayAtoms
import Hilbert16.EliminationCharts.ReplayGenerators
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationCharts.TaylorErrors
import Hilbert16.EliminationCharts.TaylorWordErrors
/-!
# Differentiated atom and generator replay on actual segments

Finite full-jet bounds on the retained transverse segment supply every
scalar remainder needed by the coordinate-word recurrence. The loss is the
word length, plus the fixed generator moderation exponent when applicable.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {D : ℕ} {f : Space D → ℝ} {x : Space D} {r : NumericalWidth}

/-- A common finite bound for the original jets on the actual segment
controls every differentiated reverse Taylor error. The order loss is the
word length, independent of the chosen Taylor depth.
Source: `05-elimination.tex:270–282,307–314,454–470`. -/
theorem reverseTaylor_word_error_on_segment (slot : Fin D) (word : List (Fin D))
    (J T : ℕ) (hJ : word.length < J) (hTJ : T + word.length ≤ J)
    (C : ℝ) (hC : 0 ≤ C) (hw : |x slot| ≤ 1)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℝ f (coordinateLine slot x (-x slot) t))
    (hjets : ∀ l : ℕ, l ≤ J + word.length → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ l f (coordinateLine slot x (-x slot) t)‖ ≤ C) :
    |ambientJet word (reverseTaylorError slot J f) x| ≤
      (2 : ℝ) ^ word.length * (C * |x slot| ^ T) := by
  have hf0 : AnalyticAt ℝ f x := by
    simpa only [coordinateLine, zero_smul, add_zero] using hf 0 (by simp)
  have hfc : AnalyticAt ℝ f (transverseCenter slot x) := by
    simpa only [coordinateLine_to_center] using hf 1 (by simp)
  apply abs_ambientJet_reverseTaylorError_le slot word J hJ.le _ hf0 hfc
  intro v hv L hlow hhigh
  have hL : 0 < L := by omega
  have hrem := reverseTaylor_error_on_segment slot L hL C
    (fun t ht => analyticAt_ambientJet (hf t ht) v)
    (fun t ht => (norm_iteratedFDeriv_ambientJet_le (hf t ht) v L).trans
      (hjets (L + v.length) (by omega) t ht))
  change |reverseTaylor slot L (ambientJet v f) x -
    ambientJet v f (transverseCenter slot x)| ≤ _
  calc
    _ ≤ C * |x slot| ^ L / (Nat.factorial (L - 1) : ℝ) := hrem
    _ ≤ C * |x slot| ^ L := div_le_self (by positivity) (by
      exact_mod_cast Nat.factorial_pos (L - 1))
    _ ≤ C * |x slot| ^ T := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg _) hw (by omega)) hC

/-- Finitely many eventual full-jet bounds have a common constant and
start, while retaining their original weight and actual region. -/
theorem finite_uniform_jet_bound (a : ℕ → Space D → ℝ) (region : ℕ → Set (Space D))
    (weight : ℕ → ℝ) (hweight : ∀ q, 0 ≤ weight q) (order : ℕ)
    (hjets : ∀ l : ℕ, l ≤ order → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop,
      ∀ x ∈ region q, ‖iteratedFDeriv ℝ l (a q) x‖ ≤ C * weight q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, ∀ l : ℕ, l ≤ order →
      ∀ x ∈ region q, ‖iteratedFDeriv ℝ l (a q) x‖ ≤ C * weight q := by
  choose C hC hbound using fun l : Fin (order + 1) =>
    hjets l.val (Nat.le_of_lt_succ l.isLt)
  let K : ℝ := ∑ l : Fin (order + 1), C l
  have hK : 0 < K := Finset.sum_pos (fun l _ => hC l) (by simp)
  have hCK (l : Fin (order + 1)) : C l ≤ K :=
    Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ l)
  refine ⟨K, hK, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hbound] with q hq l hl x hx
  exact (hq ⟨l, by omega⟩ x hx).trans
    (mul_le_mul_of_nonneg_right (hCK _) (hweight q))

/-- Every named base jet of a packet atom has arbitrary prescribed accuracy
after further ambient differentiation. The fixed Taylor depth pays the
length of the further word.
Source: `05-elimination.tex:270–282,307–314,454–470`. -/
theorem replay_atom_word_accuracy (B : ReplayBasis D r) (i : Fin B.atomCount)
    (baseWord word : List (Fin D)) (T J : ℕ)
    (hJ : word.length < J) (hTJ : T + word.length ≤ J) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in atTop, ∀ x ∈ B.region q,
      |ambientJet word (reverseTaylorError B.slot J
        (ambientJet baseWord ((B.atom i).value q))) x| ≤
        K * r.value q ^ T := by
  have hconst : 0 < B.transverseConstant := B.transverseConstant_positive
  obtain ⟨C, hC, hjet⟩ := finite_uniform_jet_bound
    (fun q => ambientJet baseWord ((B.atom i).value q)) B.region (fun _ => 1)
    (by intro q; norm_num) (J + word.length) (fun l _ => by
      simpa only [mul_one] using replay_atom_word_jets B i baseWord l)
  let K : ℝ := (2 : ℝ) ^ word.length * C * B.transverseConstant ^ T
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  have hsmall : ∀ᶠ q in atTop, B.transverseConstant * r.value q ≤ 1 := by
    have ht : Tendsto (fun q => B.transverseConstant * r.value q) atTop (𝓝 0) := by
      simpa only [mul_zero] using r.tends_zero.const_mul B.transverseConstant
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => h.le
  filter_upwards [hjet, B.atom_room i, hsmall] with q hq hroom hs x hx
  have hsegment := replay_segment_mem B q x hx
  have h := reverseTaylor_word_error_on_segment B.slot word J T hJ hTJ C hC.le
    ((B.thickness q x hx).trans hs)
    (fun t ht => analyticAt_ambientJet ((B.atom i).analytic q _ (hroom (hsegment t ht))) baseWord)
    (fun l hl t ht => by simpa only [mul_one] using hq l hl _ (hsegment t ht))
  calc
    _ ≤ (2 : ℝ) ^ word.length * (C * |x B.slot| ^ T) := h
    _ ≤ (2 : ℝ) ^ word.length * (C * (B.transverseConstant * r.value q) ^ T) := by
      gcongr
      exact B.thickness q x hx
    _ = K * r.value q ^ T := by dsimp [K]; rw [mul_pow]; ring

/-- One generator loss is chosen before every ambient word and every
accuracy/depth request. The functions and Taylor depth in the estimate
are the actual chosen ones throughout.
Source: `05-elimination.tex:284–314,454–470`. -/
theorem replay_generator_word_accuracy (B : ReplayBasis D r) (i : Fin B.generatorCount) :
    ∃ N : ℕ, ∀ (word : List (Fin D)) (T J : ℕ), word.length < J →
      T + N + word.length ≤ J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in atTop,
        ∀ x ∈ B.region q,
          |ambientJet word (reverseTaylorError B.slot J (B.generator i q)) x| ≤
            K * r.value q ^ T := by
  obtain ⟨N, hjet⟩ := generator_power_jets B i
  refine ⟨N, fun word T J hJ hTJ => ?_⟩
  have hconst : 0 < B.transverseConstant := B.transverseConstant_positive
  obtain ⟨C, hC, hbound⟩ := finite_uniform_jet_bound (B.generator i) B.region
    (fun q => (r.value q ^ N)⁻¹) (by
      intro q
      exact inv_nonneg.mpr (pow_nonneg (r.positive q).le N)) (J + word.length)
    (fun l _ => by simpa only [div_eq_mul_inv] using hjet l)
  let K : ℝ := (2 : ℝ) ^ word.length * C * B.transverseConstant ^ (T + N)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  have hsmall : ∀ᶠ q in atTop, B.transverseConstant * r.value q ≤ 1 := by
    have ht : Tendsto (fun q => B.transverseConstant * r.value q) atTop (𝓝 0) := by
      simpa only [mul_zero] using r.tends_zero.const_mul B.transverseConstant
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => h.le
  filter_upwards [hbound, B.generator_room i, hsmall] with q hq hroom hs x hx
  have hrpos : 0 < r.value q := r.positive q
  have hr : r.value q ≠ 0 := (r.positive q).ne'
  have hsegment := replay_segment_mem B q x hx
  have h := reverseTaylor_word_error_on_segment B.slot word J (T + N) hJ hTJ
    (C / r.value q ^ N) (by positivity) ((B.thickness q x hx).trans hs)
    (fun t ht => B.generator_analytic i q _ (hroom (hsegment t ht)))
    (fun l hl t ht => by simpa only [div_eq_mul_inv] using hq l hl _ (hsegment t ht))
  calc
    _ ≤ (2 : ℝ) ^ word.length * (C / r.value q ^ N * |x B.slot| ^ (T + N)) := h
    _ ≤ (2 : ℝ) ^ word.length *
        (C / r.value q ^ N * (B.transverseConstant * r.value q) ^ (T + N)) := by
      gcongr
      exact B.thickness q x hx
    _ = K * r.value q ^ T := by
      dsimp [K]
      rw [mul_pow, pow_add]
      field_simp
      ring

#print axioms reverseTaylor_word_error_on_segment
#print axioms finite_uniform_jet_bound
#print axioms replay_atom_word_accuracy
#print axioms replay_generator_word_accuracy

end Hilbert16.EliminationCharts
