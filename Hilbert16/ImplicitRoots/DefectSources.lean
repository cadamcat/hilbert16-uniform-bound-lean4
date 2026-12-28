import Mathlib.Algebra.BigOperators.Field
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFiniteJets
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeField
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorDefect
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.RootSources.ComplexImplicitDefectSources
import Hilbert16.Blueprint.FlagCalculus.RootSources.ComplexRootDefectEstimate
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ImplicitRoots.ComplexGraph
import Hilbert16.ImplicitRoots.ComplexJets
import Hilbert16.ImplicitRoots.DefectBounds
import Hilbert16.ImplicitRoots.Defects
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.ImplicitBounds
/-!
# Supported defect sources of the implicit graph

Every differentiated graph defect is bounded by a fixed constant times the
largest differentiated ambient defect at the root. Splitting each graph
defect in proportion to the source weights therefore keeps every source's
support, cost and precision, and changes only the prefactor.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint

variable {p q : ℕ}

/-- Graph defects are controlled by ambient defects at the root, with a constant fixed before
the equation. -/
theorem graph_defect_le (r : ℕ) (M L : ℝ) (hM : 1 ≤ M) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (P : ComplexTubeEquation p q) (T : ComplexTubeTrial P N)
      (B : ComplexTubeRoot T), ComplexRootFieldBounds P (r + 1) M L →
      ∀ y ∈ P.sourceDomain, ∀ D₀ : ℝ, 0 ≤ D₀ →
        (∀ (h' : Fin (p + q)) (word : List (ComplexDerivativeSlot (p + q))),
          word.length ≤ r → ‖complexVectorJet word (complexVectorDefect h' (complexTubeField P))
            (Fin.append y (B.value y))‖ ≤ D₀) →
        ∀ (h : Fin p) (word : List (ComplexDerivativeSlot p)), word.length ≤ r →
          ‖complexVectorJet word (complexVectorDefect h B.value) y‖ ≤ C * D₀ := by
  set κ : ℝ := (Fintype.card (ComplexDerivativeSlot (p + q)) : ℝ)
  set Q : ℝ := (κ + 1) ^ (r + 1)
  set K : ℝ := 2 * L
  have hκ : 0 ≤ κ := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hK : 0 ≤ K := by positivity
  have hM' : 0 ≤ Q * M := by positivity
  set β := boundSeq (Q * M) K 1 1 (r + 1)
  have hβ0 : 0 ≤ β := boundSeq_nonneg _ _ _ _ _
  set Cd := defSeq (Q * M) K 1 1 Q β (r + 1)
  refine ⟨Cd, defSeq_nonneg _ _ _ _ _ _ _, ?_⟩
  intro N P T B hFB y hy D₀ hD₀ hamb h word hw
  set G := tubeGraph B (r + 1)
  have hJ : ∀ y ∈ G.U, ‖(G.jacobian y).symm.toContinuousLinearMap‖ ≤ K := fun y hy =>
    (B.inverse_bound y hy).trans (by linarith [hFB.inverse])
  have hF : ∀ y ∈ G.U, ∀ j, 1 ≤ j → j ≤ G.order →
      ‖iteratedFDeriv ℝ j G.F (G.point y)‖ ≤ Q * M := by
    intro y hy j hj1 hj
    rw [tubeGraph_point]
    refine (field_iteratedFDeriv_le hFB (by linarith) hy (B.room y hy) hj1 (by
      simp only [G, tubeGraph] at hj; omega)).trans ?_
    gcongr
    exact pow_length_le (by simpa [G, tubeGraph] using hj) hκ
  have hβ : ∀ j, 1 ≤ j → j ≤ G.order → ‖iteratedFDeriv ℝ j G.v y‖ ≤ β := by
    intro j hj1 hj
    exact (G.bounded hM' hK norm_cSrc_le norm_cUnk_le hJ hF j hj1 hj y hy).trans
      (boundSeq_mono _ _ _ _ (by simpa [G, tubeGraph] using hj))
  have hpt : G.point y ∈ flatTube P := by
    rw [tubeGraph_point]; exact append_mem_flatTube P (B.room y hy)
  have hD : ∀ l, 1 ≤ l → l ≤ G.order → ∀ (w : Fin l → ComplexSpace (p + q)) (i₀ : Fin l),
      i₀.val + 1 = l → ∀ x,
        ‖iteratedFDeriv ℝ l G.F (G.point y) (Function.update w i₀ (Complex.I • x)) -
          Complex.I • iteratedFDeriv ℝ l G.F (G.point y) (Function.update w i₀ x)‖ ≤
          Q * D₀ * ∏ i, ‖Function.update w i₀ x i‖ := by
    intro l hl1 hl w i₀ hi₀ x
    have hlr : l ≤ r + 1 := by simpa [G, tubeGraph] using hl
    refine (twist_bound_update _ hD₀ hl1 (fun n hn t h' => ?_) w i₀ hi₀ x).trans ?_
    · subst hn
      simp only [Fin.cast_eq_self]
      have := hamb h' (List.ofFn t) (by simp; omega)
      have hGpt : G.point y = Fin.append y (B.value y) := tubeGraph_point B (r + 1) y
      rw [hGpt] at hpt ⊢
      rw [complexVectorJet_defect_ofFn (flatTube_open P) (complexTubeField_contDiffOn P) h' t
        hpt] at this
      exact this
    · have h2 : 0 ≤ ∏ i, ‖Function.update w i₀ x i‖ := by positivity
      gcongr
      exact pow_length_le hlr hκ
  -- the graph defect as a twisted derivative
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) B.value P.sourceDomain := B.smooth
  rw [complexVectorJet_defect_eq P.source_open hsm h word hy]
  set l := (word.map (complexFrame p).vec).length
  have hl : l = word.length := by simp [l]
  set ds : Fin l → ComplexSpace p := fun i => (word.map (complexFrame p).vec).get i
  have hupd : ∀ x, (Fin.snoc ds x : Fin (l + 1) → ComplexSpace p) =
      Function.update (Fin.snoc ds 0) (Fin.last l) x := fun x => by
    rw [Fin.update_snoc_last]
  rw [hupd (Complex.I • Pi.single h 1), hupd (Pi.single h 1)]
  have hmain := G.defect_bound (fun y => cSrc_I y) (fun x => cUnk_I x) hM' hK norm_cSrc_le
    norm_cUnk_le hQ hβ0 hD₀ hy (hJ y hy) (hF y hy) hβ hD (l + 1) (by omega)
    (by simp only [G, tubeGraph]; omega) (Fin.snoc ds 0) (Fin.last l) (by simp)
    (Pi.single h 1)
  refine hmain.trans ?_
  rw [← hupd (Pi.single h 1)]
  have hprod : ∏ i, ‖(Fin.snoc ds (Pi.single h 1) : Fin (l + 1) → ComplexSpace p) i‖ ≤ 1 := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    refine mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
      (norm_nonneg _) (by simp [Pi.norm_single])
    simp only [ds, List.get_eq_getElem, List.getElem_map]
    exact norm_complexFrame_vec_le _
  have hCd : defSeq (Q * M) K 1 1 Q β (l + 1) ≤ Cd := defSeq_mono _ _ _ _ _ _ (by omega)
  have hd0 : 0 ≤ defSeq (Q * M) K 1 1 Q β (l + 1) := defSeq_nonneg _ _ _ _ _ _ _
  calc defSeq (Q * M) K 1 1 Q β (l + 1) * D₀ *
        ∏ i, ‖(Fin.snoc ds (Pi.single h 1) : Fin (l + 1) → ComplexSpace p) i‖
      ≤ defSeq (Q * M) K 1 1 Q β (l + 1) * D₀ * 1 := by gcongr
    _ ≤ Cd * D₀ := by rw [mul_one]; gcongr

end Hilbert16.ImplicitRoots

namespace Hilbert16.Blueprint.Packages

open Set Filter Metric Hilbert16.ImplicitRoots

theorem complex_implicit_defect_sources_proof (p q r : ℕ) (M L K : ℝ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (P : ComplexTubeEquation p q)
      (T : ComplexTubeTrial P N) (B : ComplexTubeRoot T),
      ComplexRootFieldBounds P (r + 1) M L → ComplexRootFiniteJets B (r + 1) K →
      ∀ (count : ℕ) (A : ℝ) (S : ComplexImplicitDefectSources B r count A),
        Nonempty (ComplexRootDefectEstimate S C) := by
  classical
  obtain ⟨Cd, hCd, hgraph⟩ := graph_defect_le (p := p) (q := q) r M L hM hL
  refine ⟨Cd + 1, by linarith, fun N P T B hFB _ count A S => ?_⟩
  -- source weights
  set ρ : Fin count → ComplexSpace p → ℝ := fun a y =>
    if (∃ (h' : Fin (p + q)) (word : List (ComplexDerivativeSlot (p + q))),
      word.length ≤ r ∧ S.term h' word a y ≠ 0) then
      A * Real.exp (-S.precision a * S.cost a y) else 0 with hρdef
  have hA : 0 < A := S.prefactor_positive
  have hρ0 : ∀ a y, 0 ≤ ρ a y := fun a y => by
    simp only [hρdef]; split_ifs <;> positivity
  have hρle : ∀ a y, ρ a y ≤ A * Real.exp (-S.precision a * S.cost a y) := fun a y => by
    simp only [hρdef]; split_ifs <;> [exact le_rfl; positivity]
  set σ : ComplexSpace p → ℝ := fun y => ∑ a, ρ a y with hσdef
  have hσ0 : ∀ y, 0 ≤ σ y := fun y => Finset.sum_nonneg fun a _ => hρ0 a y
  have hamb : ∀ y ∈ P.sourceDomain, ∀ (h' : Fin (p + q))
      (word : List (ComplexDerivativeSlot (p + q))), word.length ≤ r →
      ‖complexVectorJet word (complexVectorDefect h' (complexTubeField P))
        (Fin.append y (B.value y))‖ ≤ σ y := by
    intro y hy h' word hw
    rw [S.exact_defect h' word hw y hy]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    by_cases ht : S.term h' word a y = 0
    · rw [ht, norm_zero]; exact hρ0 a y
    · have : ρ a y = A * Real.exp (-S.precision a * S.cost a y) := by
        simp only [hρdef]; rw [if_pos ⟨h', word, hw, ht⟩]
      rw [this]
      exact S.bound h' word hw a y hy
  set g : Fin p → List (ComplexDerivativeSlot p) → ComplexSpace p → ComplexSpace q :=
    fun h word y => complexVectorJet word (complexVectorDefect h B.value) y
  have hg : ∀ y ∈ P.sourceDomain, ∀ h word, word.length ≤ r → ‖g h word y‖ ≤ Cd * σ y :=
    fun y hy h word hw => hgraph N P T B hFB y hy (σ y) (hσ0 y) (hamb y hy) h word hw
  refine ⟨{
    source := fun h word _ a y => if σ y = 0 then 0 else (ρ a y / σ y) • g h word y
    supported := fun h word hw a => by
      intro y hy
      simp only [Function.mem_support] at hy
      by_cases hσy : σ y = 0
      · simp [hσy] at hy
      · rw [if_neg hσy] at hy
        have hρa : ρ a y ≠ 0 := by
          intro h0; apply hy; rw [h0, zero_div, zero_smul]
        have hcond : ∃ (h' : Fin (p + q)) (word : List (ComplexDerivativeSlot (p + q))),
            word.length ≤ r ∧ S.term h' word a y ≠ 0 := by
          by_contra hno
          apply hρa
          simp only [hρdef]; rw [if_neg hno]
        obtain ⟨h', word', hw', hne⟩ := hcond
        exact S.supported h' word' hw' a hne
    bound := fun h word hw a y hy => by
      by_cases hσy : σ y = 0
      · rw [if_pos hσy, norm_zero]; positivity
      · rw [if_neg hσy, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (hρ0 a y) (hσ0 y))]
        have hσpos : 0 < σ y := lt_of_le_of_ne (hσ0 y) (Ne.symm hσy)
        calc ρ a y / σ y * ‖g h word y‖ ≤ ρ a y / σ y * (Cd * σ y) :=
              mul_le_mul_of_nonneg_left (hg y hy h word hw) (div_nonneg (hρ0 a y) (hσ0 y))
          _ = Cd * ρ a y := by field_simp
          _ ≤ (Cd + 1) * ρ a y := by nlinarith [hρ0 a y]
          _ ≤ (Cd + 1) * (A * Real.exp (-S.precision a * S.cost a y)) := by
              gcongr; exact hρle a y
          _ = (Cd + 1) * A * Real.exp (-S.precision a * S.cost a y) := by ring
    exact_defect := fun h word hw y hy => by
      show g h word y = _
      by_cases hσy : σ y = 0
      · simp only [if_pos hσy, Finset.sum_const_zero]
        have := hg y hy h word hw
        rw [hσy, mul_zero] at this
        exact norm_le_zero_iff.mp this
      · simp only [if_neg hσy]
        rw [← Finset.sum_smul, ← Finset.sum_div, div_self hσy, one_smul] }⟩

#print axioms Hilbert16.Blueprint.Packages.complex_implicit_defect_sources_proof

end Hilbert16.Blueprint.Packages
