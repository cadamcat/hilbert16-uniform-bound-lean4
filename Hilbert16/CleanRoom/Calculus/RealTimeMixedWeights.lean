import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathEquation
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealTimeUnknownPoint
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.WeightedMixedJets
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.RealJets
/-! # Weighted old-equation bounds at the real comparison samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.EliminationNumerics
open scoped BigOperators ContDiff

variable {p q : ℕ}

/-- Insert the real path and keep the unknown coordinates independent. -/
def realTimeIndependentInput (path : ℝ → Space p) (z : Space (1 + q)) : Space (p + q) :=
  Fin.append (path (z 0)) (fun i => z (Fin.natAdd 1 i))

theorem realTimeIndependentInput_smoothAt {path : ℝ → Space p} {z : Space (1 + q)} {d : ℕ}
    (smooth : ContDiffAt ℝ d path (z 0)) : ContDiffAt ℝ d (realTimeIndependentInput path) z := by
  have atTime := smooth.comp z (contDiff_apply ℝ ℝ (0 : Fin (1 + q))).contDiffAt
  have atUnknown : ContDiff ℝ d (fun w : Space (1 + q) => fun i : Fin q => w (Fin.natAdd 1 i)) :=
    contDiff_pi.mpr fun _ => contDiff_apply _ _ _
  have appended := (appendL ℝ ℝ p q).contDiff.contDiffAt.comp z (atTime.prodMk atUnknown.contDiffAt)
  exact appended.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w =>
    (appendL_apply ℝ ℝ p q (path (w 0), fun i => w (Fin.natAdd 1 i))).symm)

private theorem realTimeInput_unknownProjection {path : ℝ → Space p} {z : Space (1 + q)} {r : ℕ}
    (smooth : ContDiffAt ℝ r path (z 0)) (word : Fin r → Fin (1 + q))
    (i : Fin q) :
    (iteratedFDeriv ℝ r (realTimeIndependentInput path) z (fun l => (realFrame (1 + q)).vec (word l)))
      (Fin.natAdd p i) = iteratedFDeriv ℝ r (fun w : Space (1 + q) => w (Fin.natAdd 1 i)) z
        (fun l => (realFrame (1 + q)).vec (word l)) := by
  let read : Space (p + q) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.natAdd p i)
  let original : Space (1 + q) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.natAdd 1 i)
  have projection : read ∘ realTimeIndependentInput path = original := by
    funext w
    change Fin.append (path (w 0)) (fun l => w (Fin.natAdd 1 l)) (Fin.natAdd p i) = w (Fin.natAdd 1 i)
    exact Fin.append_right _ _ _
  let directions := fun l => (realFrame (1 + q)).vec (word l)
  have fact := read.iteratedFDeriv_comp_left (realTimeIndependentInput_smoothAt smooth) (i := r) le_rfl
  rw [projection] at fact
  have actual := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin r => Space (1 + q)) ℝ =>
    L directions) fact
  exact actual.symm

/-- A derivative block containing a time direction has no unknown coordinates.
The unknown block is linear in its own directions and constant in time.
Source: `04-calculus.tex:683–687,856–869,943–967`. -/
theorem realTimeInput_timeBlock_unknown_eq_zero {path : ℝ → Space p} {z : Space (1 + q)} {r : ℕ}
    (smooth : ContDiffAt ℝ r path (z 0)) (word : Fin r → Fin (1 + q))
    (e : Fin r) (time : word e = 0) (i : Fin q) :
    (iteratedFDeriv ℝ r (realTimeIndependentInput path) z (fun l => (realFrame (1 + q)).vec (word l)))
      (Fin.natAdd p i) = 0 := by
  rw [realTimeInput_unknownProjection smooth word i]
  let original : Space (1 + q) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.natAdd 1 i)
  let directions := fun l => (realFrame (1 + q)).vec (word l)
  change iteratedFDeriv ℝ r (⇑original) z directions = 0
  cases r with
  | zero => exact Fin.elim0 e
  | succ r =>
    cases r with
    | zero =>
      rw [iteratedFDeriv_one_apply, original.fderiv]
      have e_zero : (0 : Fin (0 + 1)) = e := Fin.ext (by have bound := e.isLt; omega)
      have first : word 0 = 0 := (congrArg word e_zero).trans time
      have notTime : Fin.natAdd 1 i ≠ (0 : Fin (1 + q)) := by
        intro h
        have vals := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_zero] at vals
        omega
      simp [directions, first, realFrame, original, Pi.single_apply, notTime, Ne.symm notTime]
    | succ r =>
      rw [iteratedFDeriv_succ_apply_right]
      simp [original.fderiv, iteratedFDeriv_succ_const]

/-- Each positive-order unknown coordinate contributes at most one to the
weights of a time–unknown input word. Source: `04-calculus.tex:856–869,943–967`. -/
theorem realTimeInput_unknown_le_one {path : ℝ → Space p} {z : Space (1 + q)} {r : ℕ}
    (positive : 0 < r) (smooth : ContDiffAt ℝ r path (z 0))
    (word : Fin r → Fin (1 + q)) (i : Fin q) :
    |(iteratedFDeriv ℝ r (realTimeIndependentInput path) z (fun l => (realFrame (1 + q)).vec (word l)))
      (Fin.natAdd p i)| ≤ 1 := by
  rw [realTimeInput_unknownProjection smooth word i]
  let original : Space (1 + q) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.natAdd 1 i)
  let directions := fun l => (realFrame (1 + q)).vec (word l)
  change |iteratedFDeriv ℝ r (⇑original) z directions| ≤ 1
  cases r with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      rw [iteratedFDeriv_one_apply, original.fderiv]
      change |(Pi.single (word 0) (1 : ℝ) : Space (1 + q)) (Fin.natAdd 1 i)| ≤ 1
      by_cases h : Fin.natAdd 1 i = word 0 <;> simp [Pi.single_apply, h, eq_comm]
    | succ r =>
      rw [iteratedFDeriv_succ_apply_right]
      simp [original.fderiv, iteratedFDeriv_succ_const]

/-- A mixed time–unknown derivative reads a finite sum of old independent derivatives,
with at least one source-coordinate derivative in every nonzero term. The supplied
weights are the bounds for the actual input factors of the same words.
Source: `04-calculus.tex:588–605,856–869,943–967`. -/
theorem realImplicitPathEquation_markedJet_le {P : RealRegularImplicitProblem p q}
    {path : ℝ → Space p} {u : ℝ} {x : Space q} {a : ℕ}
    (positive : 0 < a) (word : Fin a → Fin (1 + q)) (e : Fin a) (time : word e = 0)
    (smooth : ContDiffAt ℝ a path u)
    (old : ContDiffAt ℝ a P.equation (Fin.append (path u) x))
    (weight : Fin (p + q) → ℝ) {K : ℝ} (nonnegative : 0 ≤ K)
    (coordinates : ∀ (c : OrderedFinpartition a) r i,
      |(iteratedFDeriv ℝ (c.partSize r) (realTimeIndependentInput path) (realTimeUnknownPoint u x)
        (fun l => (realFrame (1 + q)).vec (word (c.emb r l)))) i| ≤ weight i)
    (field : ∀ r, 1 ≤ r → r ≤ a → ∀ t : Fin r → Fin (p + q),
      (∃ i : Fin r, t i ∈ range (Fin.castAdd q : Fin p → Fin (p + q))) →
      (∏ k, weight (t k)) * ‖iteratedFDeriv ℝ r P.equation (Fin.append (path u) x)
        (fun k => (realFrame (p + q)).vec (t k))‖ ≤ K) :
    ‖iteratedFDeriv ℝ a (realImplicitPathEquation P path) (realTimeUnknownPoint u x)
      (fun l => (realFrame (1 + q)).vec (word l))‖ ≤
        (∑ c : OrderedFinpartition a, ((p + q : ℕ) : ℝ) ^ c.length) * K := by
  let z := realTimeUnknownPoint u x
  have position : realTimeIndependentInput path z = Fin.append (path u) x := by
    simp only [realTimeIndependentInput, z, realTimeUnknownPoint, append_time_zero, append_time_tail]
  have inputSmooth : ContDiffAt ℝ a (realTimeIndependentInput path) z := realTimeIndependentInput_smoothAt (by
    simpa only [z, realTimeUnknownPoint, append_time_zero] using smooth)
  have equationSmooth : ContDiffAt ℝ a P.equation (realTimeIndependentInput path z) := position.symm ▸ old
  let marked := range (Fin.castAdd q : Fin p → Fin (p + q))
  have supported (c : OrderedFinpartition a) : ∃ r : Fin c.length, ∀ i ∉ marked,
      (realFrame (p + q)).coord i (iteratedFDeriv ℝ (c.partSize r) (realTimeIndependentInput path) z
        (fun l => (realFrame (1 + q)).vec (word (c.emb r l)))) = 0 := by
    obtain ⟨r, l, hit⟩ : ∃ (r : Fin c.length) (l : Fin (c.partSize r)), c.emb r l = e :=
      ⟨_, _, c.emb_invEmbedding e⟩
    refine ⟨r, fun i fresh => ?_⟩
    refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) i fresh
    · exact (hj ⟨j, rfl⟩).elim
    · exact realTimeInput_timeBlock_unknown_eq_zero
        (smooth.of_le (by exact_mod_cast c.partSize_le r)) (fun l => word (c.emb r l)) l
        ((congrArg word hit).trans time) j
  change ‖iteratedFDeriv ℝ a (P.equation ∘ realTimeIndependentInput path) z
    (fun l => (realFrame (1 + q)).vec (word l))‖ ≤ _
  simpa only [Fintype.card_fin] using weightedMixedJet_le_marked (realFrame (p + q)) positive
    (fun l => (realFrame (1 + q)).vec (word l)) inputSmooth equationSmooth weight marked nonnegative
    coordinates supported (fun r hr order t hit => position.symm ▸ field r hr order t hit)

/-- The same coordinate weights bound the full mixed jet of the composed
equation when every old word pays the stated finite bound.
Source: `04-calculus.tex:46–77,540–605,683–687`. -/
theorem realImplicitPathEquation_jet_le {P : RealRegularImplicitProblem p q}
    {path : ℝ → Space p} {u : ℝ} {x : Space q} {a : ℕ}
    (positive : 0 < a) (word : Fin a → Fin (1 + q)) (smooth : ContDiffAt ℝ a path u)
    (old : ContDiffAt ℝ a P.equation (Fin.append (path u) x))
    (weight : Fin (p + q) → ℝ) {K : ℝ} (nonnegative : 0 ≤ K)
    (coordinates : ∀ (c : OrderedFinpartition a) r i,
      |(iteratedFDeriv ℝ (c.partSize r) (realTimeIndependentInput path) (realTimeUnknownPoint u x)
        (fun l => (realFrame (1 + q)).vec (word (c.emb r l)))) i| ≤ weight i)
    (field : ∀ r, 1 ≤ r → r ≤ a → ∀ t : Fin r → Fin (p + q),
      (∏ k, weight (t k)) * ‖iteratedFDeriv ℝ r P.equation (Fin.append (path u) x)
        (fun k => (realFrame (p + q)).vec (t k))‖ ≤ K) :
    ‖iteratedFDeriv ℝ a (realImplicitPathEquation P path) (realTimeUnknownPoint u x)
      (fun l => (realFrame (1 + q)).vec (word l))‖ ≤
        (∑ c : OrderedFinpartition a, ((p + q : ℕ) : ℝ) ^ c.length) * K := by
  let z := realTimeUnknownPoint u x
  have position : realTimeIndependentInput path z = Fin.append (path u) x := by
    simp only [realTimeIndependentInput, z, realTimeUnknownPoint, append_time_zero, append_time_tail]
  have inputSmooth : ContDiffAt ℝ a (realTimeIndependentInput path) z := realTimeIndependentInput_smoothAt (by
    simpa only [z, realTimeUnknownPoint, append_time_zero] using smooth)
  have equationSmooth : ContDiffAt ℝ a P.equation (realTimeIndependentInput path z) := position.symm ▸ old
  have supported (c : OrderedFinpartition a) : ∃ r : Fin c.length, ∀ i ∉ (univ : Set (Fin (p + q))),
      (realFrame (p + q)).coord i (iteratedFDeriv ℝ (c.partSize r) (realTimeIndependentInput path) z
        (fun l => (realFrame (1 + q)).vec (word (c.emb r l)))) = 0 :=
    ⟨⟨0, c.length_pos positive⟩, fun i h => (h (mem_univ i)).elim⟩
  change ‖iteratedFDeriv ℝ a (P.equation ∘ realTimeIndependentInput path) z
    (fun l => (realFrame (1 + q)).vec (word l))‖ ≤ _
  simpa only [Fintype.card_fin] using weightedMixedJet_le_marked (realFrame (p + q)) positive
    (fun l => (realFrame (1 + q)).vec (word l)) inputSmooth equationSmooth weight univ nonnegative
    coordinates supported (fun r hr order t _ => position.symm ▸ field r hr order t)

#print axioms realTimeIndependentInput_smoothAt
#print axioms realTimeInput_timeBlock_unknown_eq_zero
#print axioms realTimeInput_unknown_le_one
#print axioms realImplicitPathEquation_markedJet_le
#print axioms realImplicitPathEquation_jet_le

end Hilbert16.CleanRoom
