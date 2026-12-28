import Mathlib.Analysis.Calculus.Deriv.Comp
import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
/-! # Regular graphs retaining successive analytic coordinate shifts -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.Graphs Set
open scoped Topology

def twoStageShear (d : ℝ) : Space 2 →L[ℝ] Space 2 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,
    ContinuousLinearMap.proj 1 - d • ContinuousLinearMap.proj 0]

theorem twoStageShear_apply (d : ℝ) (y : Space 2) :
    twoStageShear d y = ![y 0, y 1 - d * y 0] := by
  ext j
  fin_cases j <;> simp [twoStageShear]

theorem twoStageShear_bijective (d : ℝ) : Function.Bijective (twoStageShear d) := by
  have hleft : Function.LeftInverse (twoStageShear (-d)) (twoStageShear d) := by
    intro y
    ext j
    fin_cases j <;> simp [twoStageShear_apply]
  have hright : Function.RightInverse (twoStageShear (-d)) (twoStageShear d) := by
    intro y
    ext j
    fin_cases j <;> simp [twoStageShear_apply]
  exact ⟨hleft.injective, hright.surjective⟩

def firstStageInput (n : ℕ) : Space (n + 2) →L[ℝ] Space (n + 1) :=
  ContinuousLinearMap.pi (Fin.lastCases (ContinuousLinearMap.proj (Fin.natAdd n 0))
    (fun j => ContinuousLinearMap.proj (Fin.castAdd 2 j)))

theorem firstStageInput_append {n : ℕ} (x : Space n) (y : Space 2) :
    firstStageInput n (Fin.append x y) = Fin.snoc x (y 0) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [firstStageInput]
  · simp [firstStageInput]

theorem analyticAt_snoc {n : ℕ} (f : Space n → ℝ) (x : Space n)
    (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y : Space n => (Fin.snoc y (f y) : Space (n + 1))) x := by
  apply AnalyticAt.pi
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [Fin.snoc_last] using hf
  · simpa only [Fin.snoc_castSucc, ContinuousLinearMap.proj_apply] using!
      (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).analyticAt x

theorem analyticAt_snoc_const {n : ℕ} (x : Space n) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => (Fin.snoc x s : Space (n + 1))) t := by
  apply AnalyticAt.pi
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [Fin.snoc_last, id] using! (analyticAt_id (𝕜 := ℝ) (z := t))
  · simpa only [Fin.snoc_castSucc] using (analyticAt_const (𝕜 := ℝ) (v := x i) (x := t))

/-- Two successive analytic graph coordinates retain their actual triangular
equations. The second equation uses the INDEPENDENT first graph coordinate,
so it is an identity throughout the enlarged ambient domain.
Source: 11-counting.tex:315–338,551–608. -/
theorem exists_two_stage_graph {n : ℕ} (U : Set (Space n)) (hU : IsOpen U)
    (f : Space n → ℝ) (hf : AnalyticOnNhd ℝ f U)
    (D : Set (Space (n + 1))) (hD : IsOpen D)
    (g : Space (n + 1) → ℝ) (hg : AnalyticOnNhd ℝ g D)
    (hroom : ∀ x ∈ U, Fin.snoc x (f x) ∈ D) :
    ∃ G : RegularGraph n 2, G.base = U ∧
      (∀ x, G.branch x = ![f x, g (Fin.snoc x (f x))]) ∧
      G.ambient = {z | firstBlockCLM n 2 z ∈ U ∧ firstStageInput n z ∈ D} ∧
      ∀ z, G.equation z =
        ![lastBlockCLM n 2 z 0 - f (firstBlockCLM n 2 z),
          lastBlockCLM n 2 z 1 - g (firstStageInput n z)] := by
  let first := firstBlockCLM n 2
  let last := lastBlockCLM n 2
  let branch : Space n → Space 2 := fun x => ![f x, g (Fin.snoc x (f x))]
  let ambient : Set (Space (n + 2)) := {z | first z ∈ U ∧ firstStageInput n z ∈ D}
  let equation : Space (n + 2) → Space 2 := fun z =>
    ![last z 0 - f (first z), last z 1 - g (firstStageInput n z)]
  have hfirst (x : Space n) (y : Space 2) : first (Fin.append x y) = x := by
    ext j
    simp [first, firstBlockCLM]
  have hlast (x : Space n) (y : Space 2) : last (Fin.append x y) = y := by
    ext j
    simp [last, lastBlockCLM]
  have hbranch : AnalyticOnNhd ℝ branch U := by
    intro x hx
    apply AnalyticAt.pi
    intro j
    fin_cases j
    · simpa [branch] using hf x hx
    · simpa [branch, Function.comp_def] using
        AnalyticAt.comp (g := g) (f := fun y => Fin.snoc y (f y))
          (hg _ (hroom x hx)) (analyticAt_snoc f x (hf x hx))
  have hequation : AnalyticOnNhd ℝ equation ambient := by
    intro z hz
    apply AnalyticAt.pi
    intro j
    fin_cases j
    · exact ((ContinuousLinearMap.proj (Fin.natAdd n 0) : Space (n + 2) →L[ℝ] ℝ).analyticAt z).sub
        (AnalyticAt.comp (g := f) (f := first) (hf _ hz.1) (first.analyticAt z))
    · exact ((ContinuousLinearMap.proj (Fin.natAdd n 1) : Space (n + 2) →L[ℝ] ℝ).analyticAt z).sub
        (AnalyticAt.comp (g := g) (f := firstStageInput n) (hg _ hz.2)
          ((firstStageInput n).analyticAt z))
  have hrestriction (x : Space n) :
      (fun y => equation (Fin.append x y)) =
        fun y : Space 2 => ![y 0 - f x, y 1 - g (Fin.snoc x (y 0))] := by
    funext y
    simp only [equation, hfirst, hlast, firstStageInput_append]
  refine ⟨{
    base := U
    base_open := hU
    branch := branch
    branch_analytic := hbranch
    equation := equation
    ambient := ambient
    ambient_open := (hU.preimage first.continuous).inter
      (hD.preimage (firstStageInput n).continuous)
    equation_analytic := hequation
    tied := ?_
    regular := ?_
    unique := ?_ }, rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  · intro x hx
    constructor
    · change first (Fin.append x (branch x)) ∈ U ∧
        firstStageInput n (Fin.append x (branch x)) ∈ D
      simpa only [hfirst, firstStageInput_append, branch, Matrix.cons_val_zero] using
        And.intro hx (hroom x hx)
    · simp [equation, hfirst, hlast, firstStageInput_append, branch]
  · intro x hx
    rw [hrestriction]
    let d := deriv (fun t => g (Fin.snoc x t)) (f x)
    have hline : HasDerivAt (fun t => g (Fin.snoc x t)) d (f x) :=
      (AnalyticAt.comp (g := g) (f := fun t => Fin.snoc x t)
        (hg _ (hroom x hx)) (analyticAt_snoc_const x (f x))).differentiableAt.hasDerivAt
    have hcomp : HasFDerivAt (fun y : Space 2 => g (Fin.snoc x (y 0)))
        (d • (ContinuousLinearMap.proj 0 : Space 2 →L[ℝ] ℝ)) (branch x) := by
      simpa only [Function.comp_def, branch, Matrix.cons_val_zero] using!
        hline.comp_hasFDerivAt (branch x)
          (ContinuousLinearMap.proj 0 : Space 2 →L[ℝ] ℝ).hasFDerivAt
    have hd : HasFDerivAt (fun y : Space 2 =>
        ![y 0 - f x, y 1 - g (Fin.snoc x (y 0))]) (twoStageShear d) (branch x) := by
      apply hasFDerivAt_pi.2
      intro j
      fin_cases j
      · simpa [twoStageShear] using!
          ((ContinuousLinearMap.proj 0 : Space 2 →L[ℝ] ℝ).hasFDerivAt.sub_const (f x))
      · simpa [twoStageShear] using!
          ((ContinuousLinearMap.proj 1 : Space 2 →L[ℝ] ℝ).hasFDerivAt.sub hcomp)
    rw [hd.fderiv]
    exact twoStageShear_bijective d
  · intro x hx y hy heq
    change equation (Fin.append x y) = 0 at heq
    simp only [equation, hfirst, hlast, firstStageInput_append] at heq
    have h0 : y 0 = f x := by
      have h := congrFun heq 0
      simpa [sub_eq_zero] using h
    have h1 : y 1 = g (Fin.snoc x (f x)) := by
      have h := congrFun heq 1
      simpa [sub_eq_zero, h0] using h
    ext j
    fin_cases j
    · exact h0
    · exact h1

#print axioms exists_two_stage_graph

end Hilbert16.TerminalModels
