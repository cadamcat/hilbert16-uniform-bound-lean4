import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.LeafProjectionMap
import Hilbert16.ExponentialMonomial.SeriesTail
/-!
# Free-direction vanishing for leaf jets

Sub-lemma of `monomialEstimates`, companion to `LeafProjectionMap.lean`:
any independent jet word containing a free-direction slot kills an
ordinary-lifted function, which is constant along free directions.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

private theorem fderiv_apply_eq_zero_of_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x v : E}
    (hinv : ∀ t : ℝ, g (x + t • v) = g x) :
    fderiv ℝ g x v = 0 := by
  by_cases hdiff : DifferentiableAt ℝ g x
  · have hx : x = (fun t : ℝ => x + t • v) 0 := by simp
    have hf : HasFDerivAt g (fderiv ℝ g x) ((fun t : ℝ => x + t • v) 0) := by
      rw [← hx]
      exact hdiff.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
      simpa using h1.const_add x
    have hcomp : HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 :=
      hf.comp_hasDerivAt 0 hline
    have hconst : HasDerivAt (fun t : ℝ => g (x + t • v)) 0 0 := by
      have : (fun t : ℝ => g (x + t • v)) = fun _ => g x := funext hinv
      rw [this]
      exact hasDerivAt_const 0 (g x)
    exact hcomp.unique hconst
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp

private theorem fderiv_translation_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (w : E)
    (hinv : ∀ y, g (y + w) = g y) (y : E) :
    fderiv ℝ g (y + w) = fderiv ℝ g y := by
  by_cases hdiff : DifferentiableAt ℝ g (y + w)
  · have hcomp : g ∘ (fun z => z + w) = g := funext hinv
    have hT : HasFDerivAt (fun z => z + w) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).add_const w
    have h_fderiv := fderiv_comp y hdiff hT.differentiableAt
    have hT_deriv : fderiv ℝ (fun z => z + w) y = ContinuousLinearMap.id ℝ E := hT.fderiv
    rw [hT_deriv] at h_fderiv
    have h_id : fderiv ℝ g (y + w) ∘SL ContinuousLinearMap.id ℝ E = fderiv ℝ g (y + w) := by
      ext u
      simp
    rw [h_id] at h_fderiv
    rw [hcomp] at h_fderiv
    exact h_fderiv.symm
  · have hdiff_y : ¬ DifferentiableAt ℝ g y := by
      intro h
      have hinv_sub : ∀ z, g (z - w) = g z := fun z => by
        have := hinv (z - w)
        simpa using this.symm
      have hcomp' : g = g ∘ (fun z => z - w) := funext (fun z => (hinv_sub z).symm)
      have hT' : HasFDerivAt (fun z => z - w) (ContinuousLinearMap.id ℝ E) (y + w) := by
        have : (fun z => z - w) = (fun z => z + (-w)) := funext (fun z => sub_eq_add_neg z w)
        rw [this]
        exact (hasFDerivAt_id (y + w)).add_const (-w)
      have : DifferentiableAt ℝ g (y + w) := by
        rw [hcomp']
        have : (fun z => z - w) (y + w) = y := by simp
        rw [← this] at h
        exact h.comp (y + w) hT'.differentiableAt
      exact hdiff this
    rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hdiff_y]

private theorem ordinaryProjection_add_free_dir_real {n k : ℕ} (s : ComplexDerivativeSlot (n + k))
    (hfree : ordinarySlotOpt s = none) (x : ComplexSpace (n + k)) (t : ℝ) :
    ordinaryProjection (x + t • (Pi.single s.1 (if s.2 then Complex.I else 1) : ComplexSpace (n + k))) =
      ordinaryProjection x := by
  ext i
  simp only [ordinaryProjection_apply, Pi.add_apply, Pi.smul_apply]
  have hne : s.1 ≠ Fin.castAdd k i := by
    intro heq
    have hlt : (Fin.castAdd k i).val < n := i.isLt
    rw [← heq] at hlt
    dsimp [ordinarySlotOpt] at hfree
    split_ifs at hfree
  rw [Pi.single_eq_of_ne' hne, smul_zero, add_zero]

private theorem complexIndependentJet_free_dir_invariant {n k : ℕ}
    (w : List (ComplexDerivativeSlot (n + k)))
    (f : ComplexSpace n → ℂ)
    (s : ComplexDerivativeSlot (n + k))
    (hfree : ordinarySlotOpt s = none)
    (x : ComplexSpace (n + k)) (t : ℝ) :
    complexIndependentJet w (fun y => f (ordinaryProjection y))
      (x + t • (Pi.single s.1 (if s.2 then Complex.I else 1) : ComplexSpace (n + k))) =
    complexIndependentJet w (fun y => f (ordinaryProjection y)) x := by
  induction w generalizing x with
  | nil =>
    dsimp [complexIndependentJet]
    rw [ordinaryProjection_add_free_dir_real s hfree]
  | cons slot rest ih =>
    dsimp [complexIndependentJet]
    let dir_s : ComplexSpace (n + k) := Pi.single s.1 (if s.2 then Complex.I else 1)
    let dir_slot : ComplexSpace (n + k) := Pi.single slot.1 (if slot.2 then Complex.I else 1)
    have hinv : ∀ y, complexIndependentJet rest (fun y => f (ordinaryProjection y)) (y + t • dir_s) =
                     complexIndependentJet rest (fun y => f (ordinaryProjection y)) y :=
      fun y => ih y
    have htrans := fderiv_translation_invariant (t • dir_s) hinv x
    have happly := congr_fun (congr_arg DFunLike.coe htrans) dir_slot
    exact happly

private theorem complexIndependentJet_head_free {n k : ℕ}
    (rest : List (ComplexDerivativeSlot (n + k)))
    (f : ComplexSpace n → ℂ) (x : ComplexSpace (n + k))
    (s : ComplexDerivativeSlot (n + k))
    (hfree : ordinarySlotOpt s = none) :
    complexIndependentJet (s :: rest) (fun y => f (ordinaryProjection y)) x = 0 := by
  dsimp [complexIndependentJet]
  let dir_s : ComplexSpace (n + k) := Pi.single s.1 (if s.2 then Complex.I else 1)
  have hinv : ∀ t : ℝ, complexIndependentJet rest (fun y => f (ordinaryProjection y)) (x + t • dir_s) =
                       complexIndependentJet rest (fun y => f (ordinaryProjection y)) x :=
    fun t => complexIndependentJet_free_dir_invariant rest f s hfree x t
  exact fderiv_apply_eq_zero_of_invariant hinv

/-- A word with a free-direction slot differentiates an ordinary-lifted
function to zero.
Sketch: induction on `w`; in the cons case, either the head slot is free
(the outer `fderiv` is along `ker ordinaryProjectionCLM`, hence vanishes
by the chain rule since the rest-jet factors as `H ∘ P`) or the free slot
lies deeper (the rest-jet is `0` by the induction hypothesis, and `fderiv`
of `0` is `0`). The all-ordinary factoring needed for the first case is
`leafProjection_jet`.
Source: 04-calculus.tex:337–354. -/
theorem leafProjection_jet_free {n k : ℕ} (w : List (ComplexDerivativeSlot (n + k)))
    (f : ComplexSpace n → ℂ) (x : ComplexSpace (n + k))
    (s : ComplexDerivativeSlot (n + k)) (hs : s ∈ w)
    (hfree : ordinarySlotOpt s = none) :
    complexIndependentJet w (fun y => f (ordinaryProjection y)) x = 0 := by
  induction w generalizing x with
  | nil => contradiction
  | cons slot rest ih =>
    rcases List.mem_cons.mp hs with rfl | hs_rest
    · exact complexIndependentJet_head_free rest f x s hfree
    · dsimp [complexIndependentJet]
      have ih_all : ∀ y, complexIndependentJet rest (fun z => f (ordinaryProjection z)) y = 0 :=
        fun y => ih y hs_rest
      have hzero : complexIndependentJet rest (fun z => f (ordinaryProjection z)) = 0 :=
        funext ih_all
      rw [hzero]
      rw [fderiv_zero]
      rfl

end Hilbert16.ExponentialMonomial
