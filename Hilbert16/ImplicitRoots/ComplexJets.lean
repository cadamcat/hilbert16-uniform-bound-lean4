import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexMarkedFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFiniteJets
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeField
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeSourceSlot
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ImplicitRoots.ComplexGraph
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.ImplicitBounds
/-!
# Finite independent jets of regular complex roots

The uniform implicit-graph bounds give one constant, depending only on the
dimensions, the order, the field bound and the inverse bound, for all
independent root jets, and the same constant times the supplied numerical
small factor for every jet containing a marked source slot.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint

variable {p q : ℕ}

theorem complexFrame_coord_apply {n : ℕ} (s : ComplexDerivativeSlot n) (w : ComplexSpace n) :
    (complexFrame n).coord s w = if s.2 then (w s.1).im else (w s.1).re := by
  rcases s with ⟨j, _ | _⟩ <;> simp [complexFrame]

theorem cSrc_marked {slots : Set (ComplexDerivativeSlot p)} {e : ComplexSpace p}
    (he : ∀ s ∉ slots, (complexFrame p).coord s e = 0) :
    ∀ s ∉ (complexTubeSourceSlot (q := q) '' slots),
      (complexFrame (p + q)).coord s (cSrc p q e) = 0 := by
  rintro ⟨i, b⟩ hs
  rw [complexFrame_coord_apply, cSrc_apply]
  refine Fin.addCases (fun j hs => ?_) (fun j _ => ?_) i hs
  · have hj : (j, b) ∉ slots := fun h => hs ⟨(j, b), h, rfl⟩
    have := he (j, b) hj
    rw [complexFrame_coord_apply] at this
    simpa using this
  · simp

theorem complexFrame_vec_marked {n : ℕ} {slots : Set (ComplexDerivativeSlot n)}
    {slot : ComplexDerivativeSlot n} (h : slot ∈ slots) :
    ∀ s ∉ slots, (complexFrame n).coord s ((complexFrame n).vec slot) = 0 := by
  intro s hs
  rw [complexFrame_coord_vec, if_neg]
  rintro rfl
  exact hs h

theorem complexVectorJet_eq_iteratedFDeriv {n : ℕ} {f : ComplexSpace n → ComplexSpace q}
    {O : Set (ComplexSpace n)} (hO : IsOpen O) {k : ℕ} (hf : ContDiffOn ℝ k f O)
    (word : List (ComplexDerivativeSlot n)) (hw : word.length ≤ k) {x : ComplexSpace n}
    (hx : x ∈ O) :
    complexVectorJet word f x = iteratedFDeriv ℝ (word.map (complexFrame n).vec).length f x
      (fun i => (word.map (complexFrame n).vec).get i) := by
  rw [complexVectorJet_eq_dirJet hO hf word hw x hx,
    dirJet_eq_iteratedFDeriv hO hf _ (by simpa using hw) x hx]

end Hilbert16.ImplicitRoots

namespace Hilbert16.Blueprint.Packages

open Set Filter Metric Hilbert16.ImplicitRoots

theorem complex_implicit_finite_jets_proof (p q r : ℕ) (M L : ℝ) (hM : 1 ≤ M) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (P : ComplexTubeEquation p q)
      (T : ComplexTubeTrial P N) (B : ComplexTubeRoot T),
      ComplexRootFieldBounds P r M L → ComplexRootFiniteJets B r C := by
  set κ : ℝ := (Fintype.card (ComplexDerivativeSlot (p + q)) : ℝ)
  set Q : ℝ := (κ + 1) ^ r
  set K : ℝ := 2 * L
  have hκ : 0 ≤ κ := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hK : 0 ≤ K := by positivity
  have hM' : 0 ≤ Q * M := by positivity
  set C₁ := boundSeq (Q * M) K 1 1 r
  set C₂ := markSeq (Q * M) K 1 1 Q r
  have hC₁ : 0 ≤ C₁ := boundSeq_nonneg _ _ _ _ _
  have hC₂ : 0 ≤ C₂ := markSeq_nonneg _ _ _ _ _ _
  refine ⟨max C₁ C₂ + 1, by positivity, fun N P T B hFB => ?_⟩
  set G := tubeGraph B r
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
  have hsmooth : ContDiffOn ℝ r B.value P.sourceDomain := B.smooth.of_le (by simp)
  refine ⟨fun word hw0 hw y hy => ?_, fun slots small hMk word hw hmark y hy => ?_⟩
  · refine (norm_complexVectorJet_le P.source_open hsmooth word hw hy).trans ?_
    refine (G.bounded hM' hK norm_cSrc_le norm_cUnk_le hJ hF _ (by simp; omega)
      (by simpa [G, tubeGraph] using hw) y hy).trans ?_
    refine (boundSeq_mono _ _ _ _ (by simpa using hw)).trans ?_
    linarith [le_max_left C₁ C₂]
  · obtain ⟨slot, hslot, hmem⟩ := hmark
    obtain ⟨n₀, hn₀⟩ := List.mem_iff_get.mp hmem
    rw [complexVectorJet_eq_iteratedFDeriv P.source_open hsmooth word hw hy]
    have hlen : (word.map (complexFrame p).vec).length = word.length := by simp
    set k₀ : Fin (word.map (complexFrame p).vec).length := Fin.cast hlen.symm n₀
    have hk₀ : (word.map (complexFrame p).vec).get k₀ = (complexFrame p).vec slot := by
      simp only [k₀, List.get_eq_getElem, List.getElem_map, Fin.coe_cast]
      rw [← hn₀]; rfl
    set SW : Set (ComplexSpace (p + q)) := {w | ∀ s ∉ (complexTubeSourceSlot ''
      (slots : Set (ComplexDerivativeSlot p))), (complexFrame (p + q)).coord s w = 0}
    have hFm : ∀ y ∈ G.U, ∀ j, 1 ≤ j → j ≤ G.order → ∀ (w : Fin j → ComplexSpace (p + q))
        (k₀ : Fin j), w k₀ ∈ SW →
        ‖iteratedFDeriv ℝ j G.F (G.point y) w‖ ≤ Q * small y * ∏ i, ‖w i‖ := by
      intro y hy j hj1 hj w k₀ hw
      rw [tubeGraph_point]
      refine (field_marked_le hMk hy (B.room y hy) (by simpa [G, tubeGraph] using hj) w k₀ hw).trans ?_
      have h1 := hMk.nonnegative y hy
      have h2 : 0 ≤ ∏ i, ‖w i‖ := by positivity
      gcongr
      exact pow_length_le (by simpa [G, tubeGraph] using hj) hκ
    have hmk := G.marked hM' hK norm_cSrc_le norm_cUnk_le hQ hJ hF
      {e | ∀ s ∉ (slots : Set (ComplexDerivativeSlot p)), (complexFrame p).coord s e = 0} SW
      (fun e he => cSrc_marked he) small (fun y hy => hMk.nonnegative y hy) hFm
      _ (by have := n₀.isLt; simp; omega) (by simpa [G, tubeGraph] using hw) y hy
      (fun i => (word.map (complexFrame p).vec).get i) k₀
      (by rw [hk₀]; exact complexFrame_vec_marked (by exact_mod_cast hslot))
    refine hmk.trans ?_
    have hprod : ∏ i, ‖(word.map (complexFrame p).vec).get i‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
        simp only [List.get_eq_getElem, List.getElem_map]
        exact norm_complexFrame_vec_le _
    have hs := hMk.nonnegative y hy
    calc markSeq (Q * M) K 1 1 Q (word.map (complexFrame p).vec).length * small y *
          ∏ i, ‖(word.map (complexFrame p).vec).get i‖
        ≤ markSeq (Q * M) K 1 1 Q (word.map (complexFrame p).vec).length * small y * 1 := by
          gcongr
          exact mul_nonneg (markSeq_nonneg _ _ _ _ _ _) hs
      _ ≤ (max C₁ C₂ + 1) * small y := by
          rw [mul_one]
          gcongr
          refine (markSeq_mono _ _ _ _ _ (by simpa using hw)).trans ?_
          linarith [le_max_right C₁ C₂]

#print axioms Hilbert16.Blueprint.Packages.complex_implicit_finite_jets_proof

end Hilbert16.Blueprint.Packages
