import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.SheetDirections
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Growth of first derivatives through a sheet

A function of the independent inputs grows at an input of a band when its first derivative vanishes in the free
directions of the nodes before the band and is at most `K exp (K f)` in all other directions. The source has the
stronger statement: ordinary derivatives are bounded and the free ones decay. Such a function, read along a sheet
whose single derivatives are bounded and vanish in the same early directions, grows with a larger constant. Along an
input whose derivative is bounded in the other directions, its derivative is at most the same exponential.
Source: `04-calculus.tex:110–127,197–213,407–447,893–905,944–963`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} (F : FlagSignature m k)

variable {F}

theorem norm_ordinaryGraphInput_le {n q : ℕ} (y : ComplexSpace (n + k)) (x : ComplexSpace q) :
    ‖ordinaryGraphInput y x‖ ≤ ‖y‖ + ‖x‖ := by
  refine norm_le_of_coordinates (by positivity) fun c => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) c
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) l
    · simp only [ordinaryGraphInput, Fin.append_left]
      exact (norm_le_pi_norm y _).trans (le_add_of_nonneg_right (norm_nonneg _))
    · simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right]
      exact (norm_le_pi_norm x _).trans (le_add_of_nonneg_left (norm_nonneg _))
  · simp only [ordinaryGraphInput, Fin.append_right]
    exact (norm_le_pi_norm y _).trans (le_add_of_nonneg_right (norm_nonneg _))

/-- A growing function read along a sheet whose single derivatives are bounded and vanish in the early free directions
grows with a larger constant. Source: `04-calculus.tex:407–447,944–963`. -/
theorem GrowthAt.graph {n q : ℕ} {h : ComplexSpace ((n + q) + k) → ℂ} {φ : ComplexSpace (n + k) → ComplexSpace q}
    {y : ComplexSpace (n + k)} {j : Fin m} {K f C : ℝ} (grow : GrowthAt F h (ordinaryGraphInput y (φ y)) j K f)
    (K0 : 0 ≤ K) (f0 : 0 ≤ f) (C0 : 0 ≤ C) (hφ : DifferentiableAt ℝ φ y)
    (bound : ∀ c imaginary, ‖complexVectorJet [(c, imaginary)] φ y‖ ≤ C)
    (early : ∀ l imaginary, F.freeNode l < j → complexVectorJet [(Fin.natAdd n l, imaginary)] φ y = 0) :
    GrowthAt F (fun x => h (ordinaryGraphInput x (φ x))) y j (K * (1 + 2 * C * (n + k))) f := by
  obtain ⟨hh, zero, le⟩ := grow
  have hΓ : HasFDerivAt (fun x => ordinaryGraphInput x (φ x))
      ((graphInputCLM n k q).comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ φ y))) y :=
    (graphInputCLM n k q).hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk hφ.hasFDerivAt)
  have whole : HasFDerivAt (fun x => h (ordinaryGraphInput x (φ x)))
      ((fderiv ℝ h (ordinaryGraphInput y (φ y))).comp
        ((graphInputCLM n k q).comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ φ y)))) y :=
    hh.hasFDerivAt.comp y hΓ
  have apply (v : ComplexSpace (n + k)) : fderiv ℝ (fun x => h (ordinaryGraphInput x (φ x))) y v =
      fderiv ℝ h (ordinaryGraphInput y (φ y)) (ordinaryGraphInput v (fderiv ℝ φ y v)) := by
    rw [whole.fderiv]
    rfl
  -- the sheet in the early directions and in the others
  let earlySet : Finset (Fin (n + k)) := Finset.univ.filter fun c => ∃ l, c = Fin.natAdd n l ∧ F.freeNode l < j
  have sheetZero (c : Fin (n + k)) (hc : c ∈ earlySet) (imaginary : Bool) : complexVectorJet [(c, imaginary)] φ y = 0 := by
    obtain ⟨l, rfl, hl⟩ := (Finset.mem_filter.mp hc).2
    exact early l imaginary hl
  have sheetLe (v : ComplexSpace (n + k)) : ‖fderiv ℝ φ y v‖ ≤ 2 * C * (n + k) * ‖v‖ := by
    refine (fderiv_le_of_single hφ earlySet (fun c _ im => bound c im) sheetZero v).trans ?_
    calc (∑ c, if c ∈ earlySet then 0 else 2 * C * ‖v c‖) ≤ ∑ _c : Fin (n + k), 2 * C * ‖v‖ := by
          refine Finset.sum_le_sum fun c _ => ?_
          split_ifs
          · positivity
          · exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v c) (by positivity)
      _ = 2 * C * (n + k) * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have sheetEarly (v : ComplexSpace (n + k)) (ord : ∀ a, v (Fin.castAdd k a) = 0)
      (late : ∀ l, j ≤ F.freeNode l → v (Fin.natAdd n l) = 0) : fderiv ℝ φ y v = 0 := by
    have h := fderiv_le_of_single hφ earlySet (fun c _ im => bound c im) sheetZero v
    have zeroSum : (∑ c, if c ∈ earlySet then (0 : ℝ) else 2 * C * ‖v c‖) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs with hc
      · rfl
      · have vc : v c = 0 := by
          induction c using Fin.addCases with
          | left a => exact ord a
          | right l =>
            by_cases jl : j ≤ F.freeNode l
            · exact late l jl
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, rfl, not_le.mp jl⟩) hc
        rw [vc, norm_zero, mul_zero]
    rw [zeroSum] at h
    exact norm_le_zero_iff.mp h
  refine ⟨whole.differentiableAt, fun v ord late => ?_, fun v late => ?_⟩
  · rw [apply, sheetEarly v ord late]
    refine zero _ (fun a => ?_) (fun l hl => ?_)
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · simp only [ordinaryGraphInput, Fin.append_left]
        exact ord a
      · simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right, Pi.zero_apply]
    · simp only [ordinaryGraphInput, Fin.append_right]
      exact late l hl
  · rw [apply]
    have input : ∀ l, F.freeNode l < j → ordinaryGraphInput v (fderiv ℝ φ y v) (Fin.natAdd (n + q) l) = 0 := by
      intro l hl
      simp only [ordinaryGraphInput, Fin.append_right]
      exact late l hl
    refine (le _ input).trans ?_
    have norm := (norm_ordinaryGraphInput_le v (fderiv ℝ φ y v)).trans (add_le_add le_rfl (sheetLe v))
    have e0 : 0 ≤ K * Real.exp (K * f) := by positivity
    have grow : Real.exp (K * f) ≤ Real.exp (K * (1 + 2 * C * (n + k)) * f) := by
      apply Real.exp_le_exp.mpr
      have : K ≤ K * (1 + 2 * C * (n + k)) := le_mul_of_one_le_right K0 (by
        have : 0 ≤ 2 * C * (n + k) := by positivity
        linarith)
      exact mul_le_mul_of_nonneg_right this f0
    calc K * Real.exp (K * f) * ‖ordinaryGraphInput v (fderiv ℝ φ y v)‖
        ≤ K * Real.exp (K * f) * (‖v‖ + 2 * C * (n + k) * ‖v‖) := mul_le_mul_of_nonneg_left norm e0
      _ = K * (1 + 2 * C * (n + k)) * Real.exp (K * f) * ‖v‖ := by ring
      _ ≤ K * (1 + 2 * C * (n + k)) * Real.exp (K * (1 + 2 * C * (n + k)) * f) * ‖v‖ := by
          gcongr

/-- Along an input whose derivative is bounded in the directions which are not early, the derivative of a growing
function is at most the same exponential. Source: `04-calculus.tex:110–127,407–447`. -/
theorem GrowthAt.along {d : ℕ} {H : ComplexSpace (d + k) → ℂ} {y : ℂ → ComplexSpace (d + k)} {z : ℂ} {j : Fin m}
    {K f D : ℝ} (grow : GrowthAt F H (y z) j K f) (K0 : 0 ≤ K) (hy : DifferentiableAt ℝ y z) (D0 : 0 ≤ D) (e : ℂ)
    (late : ∀ c : Fin (d + k), (∀ l, c = Fin.natAdd d l → j ≤ F.freeNode l) → ‖fderiv ℝ y z e c‖ ≤ D) :
    ‖fderiv ℝ (fun w => H (y w)) z e‖ ≤ K * Real.exp (K * f) * D := by
  classical
  obtain ⟨hH, zero, le⟩ := grow
  have whole : HasFDerivAt (fun w => H (y w)) ((fderiv ℝ H (y z)).comp (fderiv ℝ y z)) z :=
    hH.hasFDerivAt.comp z hy.hasFDerivAt
  have chain : fderiv ℝ (fun w => H (y w)) z e = fderiv ℝ H (y z) (fderiv ℝ y z e) := by
    rw [whole.fderiv]
    rfl
  let w := fderiv ℝ y z e
  let earlyPart : ComplexSpace (d + k) := fun c =>
    if ∃ l, c = Fin.natAdd d l ∧ F.freeNode l < j then w c else 0
  let rest : ComplexSpace (d + k) := w - earlyPart
  have split : w = earlyPart + rest := by simp only [rest, add_sub_cancel]
  have earlyZero : fderiv ℝ H (y z) earlyPart = 0 := by
    refine zero _ (fun a => ?_) (fun l hl => ?_)
    · simp only [earlyPart]
      rw [if_neg]
      rintro ⟨l, hl, -⟩
      have hv := congrArg Fin.val hl
      have := a.isLt
      simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hv
      omega
    · simp only [earlyPart]
      rw [if_neg]
      rintro ⟨l', hl', lt⟩
      have same : l = l' := by
        apply Fin.ext
        have hv := congrArg Fin.val hl'
        simp only [Fin.coe_natAdd] at hv
        omega
      subst same
      exact absurd hl (not_le.mpr lt)
  have restEarly : ∀ l, F.freeNode l < j → rest (Fin.natAdd d l) = 0 := by
    intro l hl
    simp only [rest, earlyPart, Pi.sub_apply]
    rw [if_pos ⟨l, rfl, hl⟩, sub_self]
  have restLe : ‖rest‖ ≤ D := by
    refine norm_le_of_coordinates D0 fun c => ?_
    by_cases hc : ∃ l, c = Fin.natAdd d l ∧ F.freeNode l < j
    · simp only [rest, earlyPart, Pi.sub_apply]
      rw [if_pos hc, sub_self, norm_zero]
      exact D0
    · simp only [rest, earlyPart, Pi.sub_apply]
      rw [if_neg hc, sub_zero]
      refine late c fun l hl => ?_
      by_contra lt
      exact hc ⟨l, hl, not_le.mp lt⟩
  rw [chain]
  change ‖fderiv ℝ H (y z) w‖ ≤ _
  rw [split, map_add, earlyZero, zero_add]
  exact (le rest restEarly).trans (mul_le_mul_of_nonneg_left restLe (by positivity))

#print axioms GrowthAt.graph
#print axioms GrowthAt.along

end Hilbert16.CleanRoom
