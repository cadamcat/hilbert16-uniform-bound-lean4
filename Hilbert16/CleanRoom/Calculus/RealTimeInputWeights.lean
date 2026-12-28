import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealTimeUnknownPoint
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RealIndependentJets
import Hilbert16.CleanRoom.Calculus.RealPathFrameWeights
import Hilbert16.CleanRoom.Calculus.RealTimeMixedWeights
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.RealJets
/-! # The factors of the actual time–unknown input map -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators ContDiff

/-- A source coordinate of an input block is bounded by the corresponding real path jet.
The time projection of each real frame vector has norm at most one.
Source: `04-calculus.tex:695–712,856–869,943–967`. -/
theorem realTimeInput_source_le {p q r : ℕ} {path : ℝ → Space p} {z : Space (1 + q)}
    (smooth : ContDiffAt ℝ r path (z 0)) (word : Fin r → Fin (1 + q)) (i : Fin p) :
    |(iteratedFDeriv ℝ r (realTimeIndependentInput path) z (fun l => (realFrame (1 + q)).vec (word l)))
      (Fin.castAdd q i)| ≤ |(iteratedFDeriv ℝ r path (z 0) (fun _ => 1)) i| := by
  let time : Space (1 + q) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let read : Space (p + q) →L[ℝ] Space p := coordinateSelector (Fin.castAdd q)
  let directions := fun l => (realFrame (1 + q)).vec (word l)
  have projection : read ∘ realTimeIndependentInput path = path ∘ time := by
    funext w k
    change Fin.append (path (w 0)) (fun l => w (Fin.natAdd 1 l)) (Fin.castAdd q k) = path (w 0) k
    exact Fin.append_left _ _ _
  have univSmooth : ContDiffWithinAt ℝ r path Set.univ (z 0) := smooth.contDiffWithinAt
  rcases univSmooth.contDiffOn' (m := r) le_rfl (by simp) with ⟨O, openO, center, smoothOn⟩
  have onOpen : ContDiffOn ℝ r path O := by
    simpa only [insert_eq_of_mem (mem_univ (z 0)), univ_inter] using smoothOn
  have pulled := iteratedFDeriv_compLinear_on_open time openO center onOpen
  have pushed := read.iteratedFDeriv_comp_left (realTimeIndependentInput_smoothAt smooth) (i := r) le_rfl
  rw [projection, pulled] at pushed
  have atFrame := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin r => Space (1 + q)) (Space p) =>
    L directions i) pushed
  have value : (iteratedFDeriv ℝ r (realTimeIndependentInput path) z directions) (Fin.castAdd q i) =
      (iteratedFDeriv ℝ r path (z 0) (fun l => time (directions l))) i := by
    simpa only [read, time, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, ContinuousLinearMap.proj_apply,
      coordinateSelector_apply] using atFrame.symm
  have scale : (iteratedFDeriv ℝ r path (z 0) (fun l => time (directions l))) i =
      (∏ l, time (directions l)) * (iteratedFDeriv ℝ r path (z 0) (fun _ => 1)) i := by
    have multilinear := (iteratedFDeriv ℝ r path (z 0)).map_smul_univ
      (fun l => time (directions l)) (fun _ => (1 : ℝ))
    simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using congrFun multilinear i
  have one (l : Fin r) : |time (directions l)| ≤ 1 := by
    change |(Pi.single (word l) (1 : ℝ) : Space (1 + q)) 0| ≤ 1
    by_cases h : word l = 0 <;> simp [Pi.single_apply, h, eq_comm]
  rw [value, scale, abs_mul, Finset.abs_prod]
  calc
    _ ≤ (∏ _ : Fin r, 1) * |(iteratedFDeriv ℝ r path (z 0) (fun _ => 1)) i| :=
      mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun l _ => one l))
        (abs_nonneg _)
    _ = _ := by simp

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- At one paid real sample, the ordinary time factors use the sampled jet bound,
free time factors use the common exponential weight, and the unknown factors use one.
Source: `04-calculus.tex:46–77,588–605,751–817,856–869`. -/
theorem realTimePacketInput_weights (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool)
    (j : Fin m) (first : j.val = 0) {u : ℝ}
    (inside : (u : ℂ) ∈ ((A.test i).geometry.room sign j).domain)
    {a : ℕ} (order : a ≤ R.jetOrder) (ordinaryWeight : ℝ)
    (ordinary : ∀ l r, 1 ≤ r → r ≤ a →
      ‖realJet r (fun t => ((A.test i).ordinary.real_reference t l : ℂ)) u‖ ≤ ordinaryWeight) :
    let weight : Fin ((n + k) + q) → ℝ := Fin.addCases
      (Fin.addCases (fun _ : Fin n => ordinaryWeight)
        (fun l : Fin k => Real.exp (A.commonBound * (A.test i).path.referenceLog (F.freeNode l) u)))
      (fun _ : Fin q => 1)
    ∀ x : Space q, ∀ r, 1 ≤ r → r ≤ a → ∀ word : Fin r → Fin (1 + q), ∀ l,
      |(iteratedFDeriv ℝ r (realTimeIndependentInput (packetRealSourcePath (A.test i)))
        (realTimeUnknownPoint u x) (fun s => (realFrame (1 + q)).vec (word s))) l| ≤ weight l := by
  intro weight x r low high word l
  let T := A.test i
  have roomStarted : (T.geometry.room sign j).start < u := by
    simpa only [Complex.ofReal_re] using inside.1
  have pathStarted : T.path.start < u := T.geometry.path_start.trans_lt
    ((T.geometry.common_start sign j) ▸ roomStarted)
  have smooth : ContDiffAt ℝ r (packetRealSourcePath T) u :=
    (realTestPath_analyticAt_of_domains T (T.room_ordinary_range inside).1
      (T.path.ray u pathStarted)).contDiffAt
  have atTime : ContDiffAt ℝ r (packetRealSourcePath T) ((realTimeUnknownPoint u x) 0) := by
    simpa only [realTimeUnknownPoint, append_time_zero] using smooth
  refine Fin.addCases ?_ ?_ l
  · intro l
    refine (realTimeInput_source_le atTime word l).trans ?_
    simp only [realTimeUnknownPoint, append_time_zero]
    have exactJet := realJet_component smooth l
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← exactJet]
    refine Fin.addCases (fun t => ?_) (fun t => ?_) l
    · simpa only [packetRealSourcePath, Fin.append_left, weight, Fin.addCases_left] using ordinary t r low high
    · simpa only [weight, Fin.addCases_left, Fin.addCases_right] using realSourceFreeJet_le A i sign j t
        (Fin.le_iff_val_le_val.mpr (by rw [first]; exact Nat.zero_le _)) inside (high.trans order)
  · intro l
    simpa only [weight, Fin.addCases_right] using realTimeInput_unknown_le_one low atTime word l

#print axioms realTimeInput_source_le
#print axioms realTimePacketInput_weights

end Hilbert16.CleanRoom
