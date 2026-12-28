import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
noncomputable section

namespace Hilbert16.Flows

open Filter Set
open scoped Topology

/-- Extend a trajectory segment periodically by reducing time to one fundamental interval. -/
def periodicExtension (γ : ℝ → Plane) (T t : ℝ) : Plane :=
  γ (T * Int.fract (t / T))

theorem periodicExtension_periodic (γ : ℝ → Plane) {T : ℝ} (hT : 0 < T) :
    Function.Periodic (periodicExtension γ T) T := by
  intro t
  change γ (T * Int.fract ((t + T) / T)) = γ (T * Int.fract (t / T))
  have harg : (t + T) / T = t / T + 1 := by field_simp [hT.ne']
  rw [harg]
  congr 1
  have hfract := Int.fract_add_intCast (t / T) (1 : ℤ)
  have hfract' : Int.fract (t / T + 1) = Int.fract (t / T) := by
    simpa only [Int.cast_one] using hfract
  exact congrArg (fun x : ℝ => T * x) hfract'

/-- On the chosen period interval the periodic extension agrees with its original segment, when
the segment endpoints agree. -/
theorem periodicExtension_eq_of_mem_Icc
    (γ : ℝ → Plane) {T u : ℝ} (hT : 0 < T) (hreturn : γ T = γ 0)
    (hu : u ∈ Icc 0 T) : periodicExtension γ T u = γ u := by
  by_cases huT : u < T
  · have hfrac : Int.fract (u / T) = u / T := by
      apply Int.fract_eq_self.mpr
      constructor
      · exact div_nonneg hu.1 hT.le
      · exact (div_lt_iff₀ hT).2 (by nlinarith)
    change γ (T * Int.fract (u / T)) = γ u
    rw [hfrac]
    congr 1
    field_simp [hT.ne']
  · have huEq : u = T := le_antisymm hu.2 (le_of_not_gt huT)
    subst u
    change γ (T * Int.fract (T / T)) = γ T
    have hfrac : Int.fract (T / T) = 0 := by simp [hT.ne']
    rw [hfrac]
    simp only [mul_zero]
    exact hreturn.symm

/-- A solution segment with matching endpoints extends to a global periodic solution. -/
theorem periodicExtension_isSolution
    {V : PolynomialVectorField} {γ : ℝ → Plane} {T : ℝ}
    (hT : 0 < T) (hsegment : ∀ t ∈ Icc 0 T,
      HasDerivAt γ (V.toFun (γ t)) t) (hreturn : γ T = γ 0) :
    IsSolution V (periodicExtension γ T) := by
  let F : ℝ → Plane := periodicExtension γ T
  have hFperiod : Function.Periodic F T := by
    simpa [F] using periodicExtension_periodic γ hT
  intro t
  let n : ℤ := ⌊t / T⌋
  let u : ℝ := t - n • T
  have hdecomp : u = T * Int.fract (t / T) := by
    dsimp [u, n]
    have hd := Int.fract_div_mul_self_add_zsmul_eq T t hT.ne'
    conv_lhs =>
      arg 1
      rw [← hd]
    ring
  have huIco : u ∈ Ico 0 T := by
    rw [hdecomp]
    simpa [mul_comm] using Int.fract_div_mul_self_mem_Ico T t hT
  have huIcc : u ∈ Icc 0 T := ⟨huIco.1, huIco.2.le⟩
  have hFu : F u = γ u := by
    exact periodicExtension_eq_of_mem_Icc γ hT hreturn huIcc
  have hbase : HasDerivAt F (V.toFun (γ u)) u := by
    by_cases hu0 : u = 0
    · have hseg0 : HasDerivAt γ (V.toFun (γ 0)) 0 := by
        simpa using hsegment 0 ⟨le_rfl, hT.le⟩
      have hF0 : F 0 = γ 0 := by
        exact periodicExtension_eq_of_mem_Icc γ hT hreturn ⟨le_rfl, hT.le⟩
      have hRightEq : F =ᶠ[𝓝[ Ici (0 : ℝ)] 0] γ := by
        change ∀ᶠ s in 𝓝[ Ici (0 : ℝ)] 0, F s = γ s
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hT] with s hsball
        intro hs
        have hs0 : 0 ≤ s := hs
        have hsT : s < T := by
          have hdist : dist s 0 < T := Metric.mem_ball.mp hsball
          simpa [Real.dist_eq, abs_of_nonneg hs0] using hdist
        exact periodicExtension_eq_of_mem_Icc γ hT hreturn ⟨hs0, hsT.le⟩
      have hRight : HasDerivWithinAt F (V.toFun (γ 0)) (Ici 0) 0 :=
        hseg0.hasDerivWithinAt.congr_of_eventuallyEq hRightEq hF0
      let g : ℝ → Plane := fun s => γ (s + T)
      have hg : HasDerivAt g (V.toFun (γ T)) 0 := by
        have hsegT : HasDerivAt γ (V.toFun (γ T)) (0 + T) := by
          simpa using hsegment T ⟨hT.le, le_rfl⟩
        simpa [g, Function.comp_def] using hsegT.scomp 0
          ((hasDerivAt_id 0).add_const T)
      have hg' : HasDerivAt g (V.toFun (γ 0)) 0 := by
        simpa [hreturn] using hg
      have hLeftEq : F =ᶠ[𝓝[ Iic (0 : ℝ)] 0] g := by
        change ∀ᶠ s in 𝓝[ Iic (0 : ℝ)] 0, F s = g s
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hT] with s hsball
        intro hs
        have hs0 : s ≤ 0 := hs
        have habs : |s| < T := by
          have hdist : dist s 0 < T := Metric.mem_ball.mp hsball
          simpa [Real.dist_eq] using hdist
        have hsT : 0 ≤ s + T := by rw [abs_of_nonpos hs0] at habs; linarith
        have hsT' : s + T ≤ T := by linarith
        have hseg := periodicExtension_eq_of_mem_Icc γ hT hreturn ⟨hsT, hsT'⟩
        calc
          F s = F (s + T) := (hFperiod s).symm
          _ = γ (s + T) := hseg
          _ = g s := rfl
      have hF0g0 : F 0 = g 0 := by
        dsimp [g]
        calc
          F 0 = γ 0 := hF0
          _ = γ T := hreturn.symm
          _ = γ (0 + T) := by simp
      have hLeft : HasDerivWithinAt F (V.toFun (γ 0)) (Iic 0) 0 :=
        hg'.hasDerivWithinAt.congr_of_eventuallyEq hLeftEq hF0g0
      have hUnion : HasDerivWithinAt F (V.toFun (γ 0)) (Iic 0 ∪ Ici 0) 0 :=
        hLeft.union hRight
      have hsets : Iic (0 : ℝ) ∪ Ici 0 = (Set.univ : Set ℝ) := by
        ext s
        simp
      have hglobal : HasDerivAt F (V.toFun (γ 0)) 0 := by
        have hUniv : HasDerivWithinAt F (V.toFun (γ 0)) Set.univ 0 := by
          simpa [hsets] using hUnion
        simpa using hUniv
      simpa [hu0] using hglobal
    · have huPos : 0 < u := lt_of_le_of_ne huIco.1 (Ne.symm hu0)
      have huLt : u < T := huIco.2
      have hIoo : Ioo (0 : ℝ) T ∈ 𝓝 u := Ioo_mem_nhds huPos huLt
      have hEq : F =ᶠ[𝓝 u] γ := by
        filter_upwards [hIoo] with s hs
        exact periodicExtension_eq_of_mem_Icc γ hT hreturn (Ioo_subset_Icc_self hs)
      exact (hsegment u huIcc).congr_of_eventuallyEq hEq
  have hinner : HasDerivAt (fun s : ℝ => s - n • T) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (n • T)
  have hcomp : HasDerivAt (fun s : ℝ => F (s - n • T)) (V.toFun (γ u)) t := by
    simpa [Function.comp_def, u] using hbase.scomp t hinner
  have hshift (s : ℝ) : F (s - n • T) = F s := hFperiod.sub_zsmul_eq n
  have hEq : F =ᶠ[𝓝 t] (fun s : ℝ => F (s - n • T)) := by
    filter_upwards [] with s
    exact (hshift s).symm
  have hderiv := hcomp.congr_of_eventuallyEq hEq
  have hFt : F t = γ u := by
    calc
      F t = F (t - n • T) := (hshift t).symm
      _ = F u := by rfl
      _ = γ u := hFu
  change HasDerivAt F (V.toFun (F t)) t
  rw [hFt]
  exact hderiv

/-- Package a segment and its endpoint return as a global periodic trajectory. -/
theorem exists_global_periodic_solution_of_segment
    {V : PolynomialVectorField} {γ : ℝ → Plane} {T : ℝ}
    (hT : 0 < T) (hsegment : ∀ t ∈ Icc 0 T,
      HasDerivAt γ (V.toFun (γ t)) t) (hreturn : γ T = γ 0) :
    ∃ Γ : ℝ → Plane, IsSolution V Γ ∧ Function.Periodic Γ T ∧
      ∀ t ∈ Icc 0 T, Γ t = γ t := by
  refine ⟨periodicExtension γ T, periodicExtension_isSolution hT hsegment hreturn,
    periodicExtension_periodic γ hT, ?_⟩
  intro t ht
  exact periodicExtension_eq_of_mem_Icc γ hT hreturn ht

end Hilbert16.Flows
