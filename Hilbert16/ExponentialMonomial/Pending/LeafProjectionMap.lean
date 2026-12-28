import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.SeriesTail
/-!
# Ordinary-slot projection for leaf jets

Sub-lemma of `monomialEstimates`: independent jets of an ordinary-lifted
function factor through the ordinary projection. This file states the
all-ordinary case; the free-direction vanishing companion is
`LeafProjectionFree.lean`.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- Project one independent slot onto its ordinary component, if any.
A slot in a free direction (`n ≤ j.val`) has no ordinary component. -/
def ordinarySlotOpt {n k : ℕ} (s : ComplexDerivativeSlot (n + k)) :
    Option (ComplexDerivativeSlot n) :=
  if h : s.1.val < n then some (⟨s.1.val, h⟩, s.2) else none

private def ordinaryProjectionRCLM (n k : ℕ) : ComplexSpace (n + k) →L[ℝ] ComplexSpace n :=
  (ordinaryProjectionCLM n k).restrictScalars ℝ

private def ordinarySectionCLM (n k : ℕ) : ComplexSpace n →L[ℂ] ComplexSpace (n + k) :=
  ContinuousLinearMap.pi fun i =>
    if h : i.val < n then
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) ⟨i.val, h⟩
    else
      0

private def ordinarySectionRCLM (n k : ℕ) : ComplexSpace n →L[ℝ] ComplexSpace (n + k) :=
  (ordinarySectionCLM n k).restrictScalars ℝ

private theorem ordinaryProjectionCLM_section (n k : ℕ) (y : ComplexSpace n) :
    ordinaryProjectionCLM n k (ordinarySectionCLM n k y) = y := by
  ext j
  have hj : (Fin.castAdd k j).val < n := j.isLt
  simp only [ordinaryProjectionCLM, ordinarySectionCLM, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, hj, ↓reduceDIte]
  exact congrArg y (Fin.ext rfl)

private theorem ordinaryProjectionRCLM_section (n k : ℕ) (y : ComplexSpace n) :
    ordinaryProjectionRCLM n k (ordinarySectionRCLM n k y) = y :=
  ordinaryProjectionCLM_section n k y

private theorem ordinaryProjectionRCLM_pi_single (n k : ℕ) (j' : Fin n) (c : ℂ) :
    ordinaryProjectionRCLM n k (Pi.single (Fin.castAdd k j') c) = Pi.single j' c := by
  ext i
  simp only [ordinaryProjectionRCLM, ordinaryProjectionCLM, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
  by_cases hi : i = j'
  · subst hi
    simp only [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hi]
    have hne : Fin.castAdd k i ≠ Fin.castAdd k j' := by
      intro h
      apply hi
      ext
      have hval := congrArg (fun x : Fin (n + k) => x.val) h
      simpa only [Fin.val_castAdd] using hval
    rw [Pi.single_eq_of_ne hne]

private theorem fderiv_comp_ordinaryProjection (n k : ℕ) (g : ComplexSpace n → ℂ)
    (x : ComplexSpace (n + k)) (v : ComplexSpace (n + k)) :
    fderiv ℝ (fun y => g (ordinaryProjection y)) x v =
      fderiv ℝ g (ordinaryProjection x) (ordinaryProjectionRCLM n k v) := by
  let P := ordinaryProjectionRCLM n k
  let S := ordinarySectionRCLM n k
  have hP_apply (y : ComplexSpace (n + k)) : P y = ordinaryProjection y := rfl
  change fderiv ℝ (g ∘ P) x v = fderiv ℝ g (P x) (P v)
  by_cases hg : DifferentiableAt ℝ g (P x)
  · have hcomp : fderiv ℝ (g ∘ P) x = (fderiv ℝ g (P x)).comp (fderiv ℝ P x) :=
      fderiv_comp x hg P.differentiableAt
    rw [hcomp, P.fderiv]
    rfl
  · have hnot : ¬ DifferentiableAt ℝ (g ∘ P) x := by
      intro hdiff
      have hhas := hdiff.hasFDerivAt
      let A := fderiv ℝ (g ∘ P) x
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hhas
      have ht : Filter.Tendsto S (nhds 0) (nhds 0) := map_zero S ▸ S.continuous.continuousAt.tendsto
      have ho := (hhas.comp_tendsto ht).trans_isBigO (S.isBigO_id (nhds 0))
      have heq : (fun y : ComplexSpace n => (g ∘ P) (x + S y) - (g ∘ P) x - A (S y)) =
          (fun y => g (P x + y) - g (P x) - (A.comp S) y) := by
        funext y
        have hPS : P (S y) = y := ordinaryProjectionRCLM_section n k y
        simp only [Function.comp_apply, map_add, ContinuousLinearMap.coe_comp, hPS]
      have hhas_g : HasFDerivAt g (A.comp S) (P x) := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        rw [← heq]
        exact ho
      exact hg hhas_g.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hnot]
    rfl


/-- All-ordinary words differentiate through the ordinary projection:
with the mapped word as evidence, the composed jet is the ordinary jet
at the projected point.
Sketch: induction on `w` generalizing `w'`; the nil case is `rfl`, and the
cons case rewrites the outer `fderiv` through the linear projection
(`ContinuousLinearMap.hasFDerivAt` for `ordinaryProjectionCLM`, then
`Pi.single`/`proj` computation aligns `(castAdd k j', ·)` with `(j', ·)`).
Source: 04-calculus.tex:337–354. -/
theorem leafProjection_jet {n k : ℕ} (w : List (ComplexDerivativeSlot (n + k)))
    (f : ComplexSpace n → ℂ) (x : ComplexSpace (n + k))
    (w' : List (ComplexDerivativeSlot n))
    (h : w.map ordinarySlotOpt = w'.map some) :
    complexIndependentJet w (fun y => f (ordinaryProjection y)) x =
      complexIndependentJet w' f (ordinaryProjection x) := by
  induction w generalizing w' x with
  | nil =>
    cases w' with
    | nil => rfl
    | cons s' rest' => simp at h
  | cons s rest ih =>
    cases w' with
    | nil => simp at h
    | cons s' rest' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hs, hrest⟩ := h
      have hval : s.1.val < n := by
        by_contra hnot
        simp only [ordinarySlotOpt, hnot, ↓reduceDIte] at hs
        contradiction
      have hs' : s' = (⟨s.1.val, hval⟩, s.2) := by
        simp only [ordinarySlotOpt, hval, ↓reduceDIte] at hs
        exact Option.some_injective _ hs.symm
      subst hs'
      have hs1 : s.1 = Fin.castAdd k ⟨s.1.val, hval⟩ := by
        ext
        rfl
      have hfun : complexIndependentJet rest (fun y => f (ordinaryProjection y)) =
          fun y => complexIndependentJet rest' f (ordinaryProjection y) := by
        funext y
        exact ih y rest' hrest
      simp only [complexIndependentJet]
      rw [hfun]
      have hstep := fderiv_comp_ordinaryProjection n k
        (complexIndependentJet rest' f) x (Pi.single s.1 (if s.2 then Complex.I else 1))
      rw [hstep]
      have harg : ordinaryProjectionRCLM n k (Pi.single s.1 (if s.2 then Complex.I else 1)) =
          Pi.single ⟨s.1.val, hval⟩ (if s.2 then Complex.I else 1) := by
        conv_lhs => rw [hs1]
        exact ordinaryProjectionRCLM_pi_single n k ⟨s.1.val, hval⟩ (if s.2 then Complex.I else 1)
      rw [harg]

end Hilbert16.ExponentialMonomial
