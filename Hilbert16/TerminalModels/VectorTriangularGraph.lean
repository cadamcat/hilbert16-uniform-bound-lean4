import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.TerminalModels.TriangularGraph
import Hilbert16.TerminalModels.VectorTriangularGraphStatement
/-! # Regular scalar-to-vector triangular analytic graphs -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.Graphs Set
open scoped Topology

@[simp] theorem append_singleton_zero {q : ℕ} (a : ℝ) (v : Space q) :
    Fin.append (fun _ : Fin 1 => a) v (0 : Fin (1 + q)) = a := by
  change Fin.append (fun _ : Fin 1 => a) v (Fin.castAdd q (0 : Fin 1)) = a
  exact Fin.append_left _ _ _

def vectorStageShear {q : ℕ} (d : Space q) : Space (1 + q) →L[ℝ] Space (1 + q) :=
  ContinuousLinearMap.pi (Fin.append (fun _ : Fin 1 => ContinuousLinearMap.proj 0)
    (fun j => ContinuousLinearMap.proj (Fin.natAdd 1 j) - d j • ContinuousLinearMap.proj 0))

@[simp] theorem vectorStageShear_zero {q : ℕ} (d : Space q) (y : Space (1 + q)) :
    vectorStageShear d y 0 = y 0 := by
  change Fin.append (fun _ : Fin 1 => (ContinuousLinearMap.proj 0 : Space (1 + q) →L[ℝ] ℝ))
    (fun j => ContinuousLinearMap.proj (Fin.natAdd 1 j) - d j • ContinuousLinearMap.proj 0)
    (Fin.castAdd q (0 : Fin 1)) y = y 0
  simp only [Fin.append_left, ContinuousLinearMap.proj_apply]

@[simp] theorem vectorStageShear_later {q : ℕ} (d : Space q) (y : Space (1 + q)) (j : Fin q) :
    vectorStageShear d y (Fin.natAdd 1 j) = y (Fin.natAdd 1 j) - d j * y 0 := by
  simp [vectorStageShear]

theorem vectorStageShear_bijective {q : ℕ} (d : Space q) : Function.Bijective (vectorStageShear d) := by
  have hleft : Function.LeftInverse (vectorStageShear (-d)) (vectorStageShear d) := by
    intro y
    ext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      fin_cases i
      change vectorStageShear (-d) (vectorStageShear d y) 0 = y 0
      simp
    · intro i; simp
  have hright : Function.RightInverse (vectorStageShear (-d)) (vectorStageShear d) := by
    intro y
    ext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      fin_cases i
      change vectorStageShear d (vectorStageShear (-d) y) 0 = y 0
      simp
    · intro i; simp
  exact ⟨hleft.injective, hright.surjective⟩

theorem scalarStageInput_append_vector {n q : ℕ} (x : Space n) (y : Space (1 + q)) :
    scalarStageInput n q (Fin.append x y) = Fin.snoc x (y 0) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [scalarStageInput]

theorem vector_triangular_graph_proof : vectorTriangularGraphClaim := by
  intro n q U hU f hf D hD g hg hroom
  let first := firstBlockCLM n (1 + q)
  let last := lastBlockCLM n (1 + q)
  let branch : Space n → Space (1 + q) := fun x =>
    Fin.append (fun _ : Fin 1 => f x) (g (Fin.snoc x (f x)))
  let ambient : Set (Space (n + (1 + q))) :=
    {z | first z ∈ U ∧ scalarStageInput n q z ∈ D}
  let equation : Space (n + (1 + q)) → Space (1 + q) := fun z => Fin.append
    (fun _ : Fin 1 => last z 0 - f (first z))
    (fun j => last z (Fin.natAdd 1 j) - g (scalarStageInput n q z) j)
  have hfirst (x : Space n) (y : Space (1 + q)) : first (Fin.append x y) = x := by
    ext i; simp [first, firstBlockCLM]
  have hlast (x : Space n) (y : Space (1 + q)) : last (Fin.append x y) = y := by
    ext i; simp [last, lastBlockCLM]
  have hbranch0 (x : Space n) : branch x 0 = f x := append_singleton_zero _ _
  have hbranch : AnalyticOnNhd ℝ branch U := by
    intro x hx
    apply AnalyticAt.pi
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i; simpa only [branch, Fin.append_left] using hf x hx
    · intro i
      simpa only [branch, Fin.append_right, Function.comp_def] using
        analyticAt_pi_iff.mp
          (AnalyticAt.comp (g := g) (f := fun y => Fin.snoc y (f y))
            (hg _ (hroom x hx)) (analyticAt_snoc f x (hf x hx))) i
  have hequation : AnalyticOnNhd ℝ equation ambient := by
    intro z hz
    apply AnalyticAt.pi
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa only [equation, Fin.append_left] using!
        ((ContinuousLinearMap.proj (Fin.natAdd n 0) : Space (n + (1 + q)) →L[ℝ] ℝ).analyticAt z).sub
          (AnalyticAt.comp (g := f) (f := first) (hf _ hz.1) (first.analyticAt z))
    · intro i
      simpa only [equation, Fin.append_right, Function.comp_def] using!
        ((ContinuousLinearMap.proj (Fin.natAdd n (Fin.natAdd 1 i)) :
          Space (n + (1 + q)) →L[ℝ] ℝ).analyticAt z).sub
          (analyticAt_pi_iff.mp (AnalyticAt.comp (g := g) (f := scalarStageInput n q)
            (hg _ hz.2) ((scalarStageInput n q).analyticAt z)) i)
  have hrestriction (x : Space n) : (fun y => equation (Fin.append x y)) =
      fun y : Space (1 + q) => Fin.append (fun _ : Fin 1 => y 0 - f x)
        (fun j => y (Fin.natAdd 1 j) - g (Fin.snoc x (y 0)) j) := by
    funext y
    simp only [equation, hfirst, hlast, scalarStageInput_append_vector]
  refine ⟨{
    base := U
    base_open := hU
    branch := branch
    branch_analytic := hbranch
    equation := equation
    ambient := ambient
    ambient_open := (hU.preimage first.continuous).inter (hD.preimage (scalarStageInput n q).continuous)
    equation_analytic := hequation
    tied := ?_
    regular := ?_
    unique := ?_ }, rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · change first (Fin.append x (branch x)) ∈ U ∧ scalarStageInput n q (Fin.append x (branch x)) ∈ D
      simpa only [hfirst, scalarStageInput_append_vector, hbranch0] using And.intro hx (hroom x hx)
    · simp only [equation, hfirst, hlast, scalarStageInput_append_vector]
      ext j
      refine Fin.addCases ?_ ?_ j
      · intro i; simp [hbranch0]
      · intro i; simp [branch]
  · intro x hx
    rw [hrestriction x]
    let d : Space q := fun j => deriv (fun t => g (Fin.snoc x t) j) (f x)
    have hline (j : Fin q) : HasDerivAt (fun t => g (Fin.snoc x t) j) (d j) (f x) :=
      (analyticAt_pi_iff.mp (AnalyticAt.comp (g := g) (f := fun t => Fin.snoc x t)
        (hg _ (hroom x hx)) (analyticAt_snoc_const x (f x))) j).differentiableAt.hasDerivAt
    have hcomp (j : Fin q) : HasFDerivAt (fun y : Space (1 + q) => g (Fin.snoc x (y 0)) j)
        (d j • (ContinuousLinearMap.proj 0 : Space (1 + q) →L[ℝ] ℝ)) (branch x) := by
      simpa only [Function.comp_def, hbranch0] using!
        (hline j).comp_hasFDerivAt (branch x)
          (ContinuousLinearMap.proj 0 : Space (1 + q) →L[ℝ] ℝ).hasFDerivAt
    have hd : HasFDerivAt (fun y : Space (1 + q) => Fin.append (fun _ : Fin 1 => y 0 - f x)
        (fun j => y (Fin.natAdd 1 j) - g (Fin.snoc x (y 0)) j)) (vectorStageShear d) (branch x) := by
      apply hasFDerivAt_pi.2
      intro j
      refine Fin.addCases ?_ ?_ j
      · intro i
        simpa only [vectorStageShear, Fin.append_left] using!
          ((ContinuousLinearMap.proj 0 : Space (1 + q) →L[ℝ] ℝ).hasFDerivAt.sub_const (f x))
      · intro i
        simpa only [vectorStageShear, Fin.append_right] using!
          ((ContinuousLinearMap.proj (Fin.natAdd 1 i) : Space (1 + q) →L[ℝ] ℝ).hasFDerivAt.sub (hcomp i))
    rw [hd.fderiv]
    exact vectorStageShear_bijective d
  · intro x hx y hy heq
    change equation (Fin.append x y) = 0 at heq
    simp only [equation, hfirst, hlast, scalarStageInput_append_vector] at heq
    have h0 : y 0 = f x := by
      have h := congrFun heq 0
      simpa only [append_singleton_zero, Pi.zero_apply, sub_eq_zero] using h
    have h1 (j : Fin q) : y (Fin.natAdd 1 j) = g (Fin.snoc x (f x)) j := by
      have h := congrFun heq (Fin.natAdd 1 j)
      simpa only [Fin.append_right, Pi.zero_apply, sub_eq_zero, h0] using h
    ext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      fin_cases i
      change y 0 = branch x 0
      rwa [hbranch0]
    · intro i; simpa only [branch, Fin.append_right] using h1 i

#print axioms vector_triangular_graph_proof

end Hilbert16.TerminalModels
