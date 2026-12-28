import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.WordData.CyclicNext
import Hilbert16.Blueprint.Matching.WordData.WordEndpoint
import Hilbert16.Blueprint.Matching.WordData.WordEndpointPair
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.LocalTarget
import Hilbert16.MatchingSystems.WordGeometry
/-!
# Compilation of terminal letter systems into word matching systems

This file constructs a `WordMatchingSystem` from a finite sequence of terminal letters
and their individual `TerminalLetterSystem`s.
-/

noncomputable section

namespace Hilbert16.MatchingWords

open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems Set Filter
open scoped Topology

@[simp] theorem firstBlockCLM_append (n q : ℕ) (x : Space n) (y : Space q) :
    firstBlockCLM n q (Fin.append x y) = x := by
  ext i
  simp [firstBlockCLM]

@[simp] theorem lastBlockCLM_append (n q : ℕ) (x : Space n) (y : Space q) :
    lastBlockCLM n q (Fin.append x y) = y := by
  ext i
  simp [lastBlockCLM]

structure LetterWordData (k : ℕ) where
  letter : Fin k → TerminalLetter
  system : ∀ j : Fin k, TerminalLetterSystem (letter j).presentation

namespace LetterWordData

variable {k : ℕ} (W : LetterWordData k)

abbrev ParamIndex : Type := Σ j : Fin k, Fin (W.letter j).parameterCount
def parameters : ℕ := Fintype.card W.ParamIndex
def paramEquiv : Fin W.parameters ≃ W.ParamIndex := (Fintype.equivFin W.ParamIndex).symm

def parameterBlockCLM (j : Fin k) : Space W.parameters →L[ℝ] Space (W.letter j).parameterCount :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (R := ℝ) (W.paramEquiv.symm ⟨j, l⟩)

def parameter (V : PolynomialVectorField) : Space W.parameters :=
  fun i => (W.letter (W.paramEquiv i).1).parameter V (W.paramEquiv i).2

theorem parameterBlock_parameter (V : PolynomialVectorField) (j : Fin k) :
    W.parameterBlockCLM j (W.parameter V) = (W.letter j).parameter V := by
  ext l
  change (W.letter (W.paramEquiv (W.paramEquiv.symm ⟨j, l⟩)).1).parameter V
    (W.paramEquiv (W.paramEquiv.symm ⟨j, l⟩)).2 = (W.letter j).parameter V l
  rw [W.paramEquiv.apply_symm_apply]

abbrev AuxIndex : Type := Σ j : Fin k, Fin (W.system j).auxiliary
def auxiliary : ℕ := Fintype.card W.AuxIndex
def auxEquiv : Fin W.auxiliary ≃ W.AuxIndex := (Fintype.equivFin W.AuxIndex).symm

def auxBlockCLM (j : Fin k) : Space W.auxiliary →L[ℝ] Space (W.system j).auxiliary :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (R := ℝ) (W.auxEquiv.symm ⟨j, l⟩)

def mkAux (v : ∀ j : Fin k, Space (W.system j).auxiliary) : Space W.auxiliary :=
  fun i => v (W.auxEquiv i).1 (W.auxEquiv i).2

@[simp] theorem auxBlockCLM_mkAux (v : ∀ j : Fin k, Space (W.system j).auxiliary) (j : Fin k) :
    W.auxBlockCLM j (W.mkAux v) = v j := by
  ext l
  change v (W.auxEquiv (W.auxEquiv.symm ⟨j, l⟩)).1 (W.auxEquiv (W.auxEquiv.symm ⟨j, l⟩)).2 = v j l
  rw [W.auxEquiv.apply_symm_apply]

@[simp] theorem mkAux_apply_symm (v : ∀ j : Fin k, Space (W.system j).auxiliary)
    (j : Fin k) (l : Fin (W.system j).auxiliary) :
    W.mkAux v (W.auxEquiv.symm ⟨j, l⟩) = v j l := by
  change v (W.auxEquiv (W.auxEquiv.symm ⟨j, l⟩)).1 (W.auxEquiv (W.auxEquiv.symm ⟨j, l⟩)).2 = v j l
  rw [W.auxEquiv.apply_symm_apply]

@[simp] theorem mkAux_auxBlockCLM (v : Space W.auxiliary) :
    W.mkAux (fun j => W.auxBlockCLM j v) = v := by
  ext i
  change v (W.auxEquiv.symm ⟨(W.auxEquiv i).1, (W.auxEquiv i).2⟩) = v i
  have heta : (⟨(W.auxEquiv i).1, (W.auxEquiv i).2⟩ : W.AuxIndex) = W.auxEquiv i := rfl
  rw [heta, W.auxEquiv.symm_apply_apply]

def argumentSlot (j : Fin k) : Fin (W.letter j).argumentCount ↪ Fin W.auxiliary where
  toFun l := W.auxEquiv.symm ⟨j, (W.system j).argumentSlot l⟩
  inj' l1 l2 h := by
    have h1 := W.auxEquiv.symm.injective h
    have h2 : (W.system j).argumentSlot l1 = (W.system j).argumentSlot l2 :=
      eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    exact (W.system j).argumentSlot.injective h2

@[simp] theorem argumentSlot_apply (j : Fin k) (l : Fin (W.letter j).argumentCount) :
    W.argumentSlot j l = W.auxEquiv.symm ⟨j, (W.system j).argumentSlot l⟩ := rfl

def outputSlot : Fin k ↪ Fin W.auxiliary where
  toFun j := W.auxEquiv.symm ⟨j, (W.system j).outputSlot⟩
  inj' j1 j2 h := by
    have h1 := W.auxEquiv.symm.injective h
    exact (Sigma.mk.inj_iff.mp h1).1

@[simp] theorem outputSlot_apply (j : Fin k) :
    W.outputSlot j = W.auxEquiv.symm ⟨j, (W.system j).outputSlot⟩ := rfl

@[simp] theorem auxBlockCLM_apply_argumentSlot
    (v : Space W.auxiliary) (j : Fin k) (l : Fin (W.letter j).argumentCount) :
    W.auxBlockCLM j v ((W.system j).argumentSlot l) = v (W.argumentSlot j l) := rfl

@[simp] theorem auxBlockCLM_apply_outputSlot
    (v : Space W.auxiliary) (j : Fin k) :
    W.auxBlockCLM j v ((W.system j).outputSlot) = v (W.outputSlot j) := rfl

def graphInputCLM (j : Fin k) :
    Space (W.parameters + 2 * k) →L[ℝ] Space ((W.letter j).parameterCount + 4) :=
  ContinuousLinearMap.pi fun i =>
    Fin.addCases
      (fun l => (ContinuousLinearMap.proj (R := ℝ) l).comp
        ((W.parameterBlockCLM j).comp (firstBlockCLM W.parameters (2 * k))))
      (fun l => (ContinuousLinearMap.proj (R := ℝ) l).comp
        ((wordPairCLM k j).comp (lastBlockCLM W.parameters (2 * k))))
      i

theorem graphInputCLM_apply_append (j : Fin k) (p : Space W.parameters) (e : Space (2 * k)) :
    W.graphInputCLM j (Fin.append p e) =
      Fin.append (W.parameterBlockCLM j p) (wordEndpointPair e j) := by
  ext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [graphInputCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Fin.addCases_left, firstBlockCLM_append, Fin.append_left]
  · simp only [graphInputCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Fin.addCases_right, lastBlockCLM_append,
      wordPairCLM_apply, Fin.append_right]

def ambientInputCLM (j : Fin k) :
    Space ((W.parameters + 2 * k) + W.auxiliary) →L[ℝ]
      Space (((W.letter j).parameterCount + 4) + (W.system j).auxiliary) :=
  ContinuousLinearMap.pi fun i =>
    Fin.addCases
      (fun l => (ContinuousLinearMap.proj (R := ℝ) l).comp
        ((W.graphInputCLM j).comp (firstBlockCLM (W.parameters + 2 * k) W.auxiliary)))
      (fun l => (ContinuousLinearMap.proj (R := ℝ) l).comp
        ((W.auxBlockCLM j).comp (lastBlockCLM (W.parameters + 2 * k) W.auxiliary)))
      i

theorem ambientInputCLM_apply_append (j : Fin k)
    (x : Space (W.parameters + 2 * k)) (v : Space W.auxiliary) :
    W.ambientInputCLM j (Fin.append x v) =
      Fin.append (W.graphInputCLM j x) (W.auxBlockCLM j v) := by
  ext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [ambientInputCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Fin.addCases_left, firstBlockCLM_append, Fin.append_left]
  · simp only [ambientInputCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Fin.addCases_right, lastBlockCLM_append, Fin.append_right]

def wordGraphBase : Set (Space (W.parameters + 2 * k)) :=
  { x | ∀ j : Fin k, W.graphInputCLM j x ∈ (W.system j).graph.base }

def wordGraphBranch (x : Space (W.parameters + 2 * k)) : Space W.auxiliary :=
  W.mkAux fun j => (W.system j).graph.branch (W.graphInputCLM j x)

def wordGraphAmbient : Set (Space ((W.parameters + 2 * k) + W.auxiliary)) :=
  { z | ∀ j : Fin k, W.ambientInputCLM j z ∈ (W.system j).graph.ambient }

def wordGraphEquation (z : Space ((W.parameters + 2 * k) + W.auxiliary)) : Space W.auxiliary :=
  W.mkAux fun j => (W.system j).graph.equation (W.ambientInputCLM j z)

theorem wordGraphBase_open : IsOpen W.wordGraphBase := by
  have : W.wordGraphBase = ⋂ j : Fin k, (W.graphInputCLM j) ⁻¹' (W.system j).graph.base := by
    ext x; simp [wordGraphBase]
  rw [this]
  exact isOpen_iInter_of_finite fun j => (W.system j).graph.base_open.preimage (W.graphInputCLM j).continuous

theorem wordGraphBranch_analytic : AnalyticOnNhd ℝ W.wordGraphBranch W.wordGraphBase := by
  apply AnalyticOnNhd.pi
  intro i
  let j := (W.auxEquiv i).1
  let l := (W.auxEquiv i).2
  have hcomp : AnalyticOnNhd ℝ (fun x => (W.system j).graph.branch (W.graphInputCLM j x) l)
      ((W.graphInputCLM j) ⁻¹' (W.system j).graph.base) := by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) l : Space (W.system j).auxiliary →L[ℝ] ℝ).comp_analyticOnNhd
      ((W.system j).graph.branch_analytic.comp
        ((W.graphInputCLM j).analyticOnNhd ((W.graphInputCLM j) ⁻¹' (W.system j).graph.base))
        fun _ h => h)
    convert h1 using 1
    rfl
  exact hcomp.mono fun x hx => hx j

theorem wordGraphAmbient_open : IsOpen W.wordGraphAmbient := by
  have : W.wordGraphAmbient = ⋂ j : Fin k, (W.ambientInputCLM j) ⁻¹' (W.system j).graph.ambient := by
    ext z; simp [wordGraphAmbient]
  rw [this]
  exact isOpen_iInter_of_finite fun j => (W.system j).graph.ambient_open.preimage (W.ambientInputCLM j).continuous

theorem wordGraphEquation_analytic : AnalyticOnNhd ℝ W.wordGraphEquation W.wordGraphAmbient := by
  apply AnalyticOnNhd.pi
  intro i
  let j := (W.auxEquiv i).1
  let l := (W.auxEquiv i).2
  have hcomp : AnalyticOnNhd ℝ (fun z => (W.system j).graph.equation (W.ambientInputCLM j z) l)
      ((W.ambientInputCLM j) ⁻¹' (W.system j).graph.ambient) := by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) l : Space (W.system j).auxiliary →L[ℝ] ℝ).comp_analyticOnNhd
      ((W.system j).graph.equation_analytic.comp
        ((W.ambientInputCLM j).analyticOnNhd ((W.ambientInputCLM j) ⁻¹' (W.system j).graph.ambient))
        fun _ h => h)
    convert h1 using 1
    rfl
  exact hcomp.mono fun z hz => hz j

theorem wordGraph_tied (x : Space (W.parameters + 2 * k)) (hx : x ∈ W.wordGraphBase) :
    Fin.append x (W.wordGraphBranch x) ∈ W.wordGraphAmbient ∧
      W.wordGraphEquation (Fin.append x (W.wordGraphBranch x)) = 0 := by
  constructor
  · intro j
    rw [W.ambientInputCLM_apply_append]
    have hbr : W.auxBlockCLM j (W.wordGraphBranch x) =
        (W.system j).graph.branch (W.graphInputCLM j x) := W.auxBlockCLM_mkAux _ j
    rw [hbr]
    exact ((W.system j).graph.tied _ (hx j)).1
  · ext i
    change (W.system (W.auxEquiv i).1).graph.equation (W.ambientInputCLM (W.auxEquiv i).1 (Fin.append x _)) (W.auxEquiv i).2 = 0
    rw [W.ambientInputCLM_apply_append]
    have hbr : W.auxBlockCLM (W.auxEquiv i).1 (W.wordGraphBranch x) =
        (W.system (W.auxEquiv i).1).graph.branch (W.graphInputCLM (W.auxEquiv i).1 x) := W.auxBlockCLM_mkAux _ _
    rw [hbr]
    have := ((W.system (W.auxEquiv i).1).graph.tied _ (hx (W.auxEquiv i).1)).2
    rw [this]
    rfl

theorem wordGraph_unique (x : Space (W.parameters + 2 * k)) (hx : x ∈ W.wordGraphBase)
    (y : Space W.auxiliary) (hy : Fin.append x y ∈ W.wordGraphAmbient)
    (hzero : W.wordGraphEquation (Fin.append x y) = 0) : y = W.wordGraphBranch x := by
  ext i
  let j := (W.auxEquiv i).1
  let l := (W.auxEquiv i).2
  have hamb : Fin.append (W.graphInputCLM j x) (W.auxBlockCLM j y) ∈ (W.system j).graph.ambient := by
    have := hy j
    rwa [W.ambientInputCLM_apply_append] at this
  have heq : (W.system j).graph.equation (Fin.append (W.graphInputCLM j x) (W.auxBlockCLM j y)) = 0 := by
    ext m
    have h1 := congrFun hzero (W.auxEquiv.symm ⟨j, m⟩)
    let F : W.AuxIndex → ℝ := fun p => (W.system p.1).graph.equation (W.ambientInputCLM p.1 (Fin.append x y)) p.2
    have h2 : W.wordGraphEquation (Fin.append x y) (W.auxEquiv.symm ⟨j, m⟩) = F (W.auxEquiv (W.auxEquiv.symm ⟨j, m⟩)) := rfl
    have h3 : F (W.auxEquiv (W.auxEquiv.symm ⟨j, m⟩)) = F ⟨j, m⟩ := congrArg F (W.auxEquiv.apply_symm_apply ⟨j, m⟩)
    have h4 : F ⟨j, m⟩ = (W.system j).graph.equation (W.ambientInputCLM j (Fin.append x y)) m := rfl
    rw [h2, h3, h4] at h1
    rwa [W.ambientInputCLM_apply_append] at h1
  have huni := (W.system j).graph.unique (W.graphInputCLM j x) (hx j) (W.auxBlockCLM j y) hamb heq
  have heqi : W.auxEquiv.symm ⟨j, l⟩ = i := by
    have : (⟨j, l⟩ : W.AuxIndex) = W.auxEquiv i := rfl
    rw [this, W.auxEquiv.symm_apply_apply]
  have hyi : y i = W.auxBlockCLM j y l := by
    change y i = y (W.auxEquiv.symm ⟨j, l⟩)
    rw [heqi]
  rw [hyi, huni]
  rfl

theorem wordGraph_regular (x : Space (W.parameters + 2 * k)) (hx : x ∈ W.wordGraphBase) :
    Function.Bijective (fderiv ℝ (fun y => W.wordGraphEquation (Fin.append x y)) (W.wordGraphBranch x)) := by
  let F : Space W.auxiliary → Space W.auxiliary := fun y => W.wordGraphEquation (Fin.append x y)
  let b := W.wordGraphBranch x
  let B (j : Fin k) : Space (W.system j).auxiliary →L[ℝ] Space (W.system j).auxiliary :=
    fderiv ℝ (fun w => (W.system j).graph.equation (Fin.append (W.graphInputCLM j x) w))
      ((W.system j).graph.branch (W.graphInputCLM j x))
  have hB (j : Fin k) : Function.Bijective (B j) := (W.system j).graph.regular (W.graphInputCLM j x) (hx j)
  let L : Space W.auxiliary →L[ℝ] Space W.auxiliary :=
    ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (W.auxEquiv i).2).comp ((B (W.auxEquiv i).1).comp (W.auxBlockCLM (W.auxEquiv i).1))
  have hFd : HasFDerivAt F L b := by
    apply hasFDerivAt_pi.mpr
    intro i
    let j := (W.auxEquiv i).1
    let l := (W.auxEquiv i).2
    let x_j := W.graphInputCLM j x
    let b_j := (W.system j).graph.branch x_j
    have hcomp : HasFDerivAt (fun y => (W.system j).graph.equation (Fin.append x_j (W.auxBlockCLM j y)) l)
        ((ContinuousLinearMap.proj l).comp ((B j).comp (W.auxBlockCLM j))) b := by
      have hEqAn : AnalyticAt ℝ (fun w => (W.system j).graph.equation (Fin.append x_j w)) b_j := by
        have h1 : AnalyticAt ℝ (W.system j).graph.equation (Fin.append x_j b_j) :=
          (W.system j).graph.equation_analytic _ ((W.system j).graph.tied x_j (hx j)).1
        exact h1.comp (analyticAt_append_right x_j b_j)
      have hFdEq : HasFDerivAt (fun w => (W.system j).graph.equation (Fin.append x_j w)) (B j) b_j :=
        hEqAn.differentiableAt.hasFDerivAt
      have hbj : W.auxBlockCLM j b = b_j := W.auxBlockCLM_mkAux _ j
      rw [← hbj] at hFdEq
      have hcomp1 : HasFDerivAt (fun y => (W.system j).graph.equation (Fin.append x_j (W.auxBlockCLM j y)))
          ((B j).comp (W.auxBlockCLM j)) b :=
        hFdEq.comp b (W.auxBlockCLM j).hasFDerivAt
      exact (ContinuousLinearMap.proj l).hasFDerivAt.comp b hcomp1
    convert hcomp using 1
    ext y
    change (W.system j).graph.equation (W.ambientInputCLM j (Fin.append x y)) l = _
    rw [W.ambientInputCLM_apply_append]
  have hderiv : fderiv ℝ F b = L := hFd.fderiv
  rw [hderiv]
  constructor
  · intro v1 v2 hv
    have hL : L (v1 - v2) = 0 := by
      rw [map_sub, hv, sub_self]
    ext i
    let j := (W.auxEquiv i).1
    let l := (W.auxEquiv i).2
    have hBj : B j (W.auxBlockCLM j (v1 - v2)) = 0 := by
      ext m
      have hm := congrFun hL (W.auxEquiv.symm ⟨j, m⟩)
      let G : W.AuxIndex → ℝ := fun p => B p.1 (W.auxBlockCLM p.1 (v1 - v2)) p.2
      have h2 : L (v1 - v2) (W.auxEquiv.symm ⟨j, m⟩) = G (W.auxEquiv (W.auxEquiv.symm ⟨j, m⟩)) := rfl
      have h3 : G (W.auxEquiv (W.auxEquiv.symm ⟨j, m⟩)) = G ⟨j, m⟩ := congrArg G (W.auxEquiv.apply_symm_apply ⟨j, m⟩)
      have h4 : G ⟨j, m⟩ = B j (W.auxBlockCLM j (v1 - v2)) m := rfl
      rw [h2, h3, h4] at hm
      exact hm
    have hzero : W.auxBlockCLM j (v1 - v2) = 0 := (hB j).1 (by rw [map_zero]; exact hBj)
    have heqi : W.auxEquiv.symm ⟨j, l⟩ = i := by
      have : (⟨j, l⟩ : W.AuxIndex) = W.auxEquiv i := rfl
      rw [this, W.auxEquiv.symm_apply_apply]
    have hdiff : (v1 - v2) i = W.auxBlockCLM j (v1 - v2) l := by
      change (v1 - v2) i = (v1 - v2) (W.auxEquiv.symm ⟨j, l⟩)
      rw [heqi]
    have hz : (v1 - v2) i = 0 := by rw [hdiff, hzero]; rfl
    exact sub_eq_zero.mp hz
  · intro u
    choose w hw using fun j => (hB j).2 (W.auxBlockCLM j u)
    refine ⟨W.mkAux w, ?_⟩
    ext i
    let j := (W.auxEquiv i).1
    let l := (W.auxEquiv i).2
    simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    have hmk : W.auxBlockCLM j (W.mkAux w) = w j := W.auxBlockCLM_mkAux w j
    rw [hmk, hw j]
    have heqi : W.auxEquiv.symm ⟨j, l⟩ = i := by
      have : (⟨j, l⟩ : W.AuxIndex) = W.auxEquiv i := rfl
      rw [this, W.auxEquiv.symm_apply_apply]
    change u (W.auxEquiv.symm ⟨j, l⟩) = u i
    rw [heqi]

def wordGraph : RegularGraph (W.parameters + 2 * k) W.auxiliary where
  base := W.wordGraphBase
  base_open := W.wordGraphBase_open
  branch := W.wordGraphBranch
  branch_analytic := W.wordGraphBranch_analytic
  equation := W.wordGraphEquation
  ambient := W.wordGraphAmbient
  ambient_open := W.wordGraphAmbient_open
  equation_analytic := W.wordGraphEquation_analytic
  tied := W.wordGraph_tied
  unique := W.wordGraph_unique
  regular := W.wordGraph_regular

def sysInputCLM (j : Fin k) :
    Space (W.parameters + (2 * k + W.auxiliary)) →L[ℝ]
      Space ((W.letter j).parameterCount + (4 + (W.system j).auxiliary)) :=
  ContinuousLinearMap.pi fun i =>
    Fin.addCases
      (fun l => (ContinuousLinearMap.proj (R := ℝ) l).comp
        ((W.parameterBlockCLM j).comp (firstBlockCLM W.parameters (2 * k + W.auxiliary))))
      (fun l =>
        Fin.addCases
          (fun m => (ContinuousLinearMap.proj (R := ℝ) m).comp
            ((wordPairCLM k j).comp
              ((firstBlockCLM (2 * k) W.auxiliary).comp
                (lastBlockCLM W.parameters (2 * k + W.auxiliary)))))
          (fun m => (ContinuousLinearMap.proj (R := ℝ) m).comp
            ((W.auxBlockCLM j).comp
              ((lastBlockCLM (2 * k) W.auxiliary).comp
                (lastBlockCLM W.parameters (2 * k + W.auxiliary)))))
          l)
      i

theorem sysInputCLM_apply_append (j : Fin k)
    (p : Space W.parameters) (e : Space (2 * k)) (v : Space W.auxiliary) :
    W.sysInputCLM j (Fin.append p (Fin.append e v)) =
      Fin.append (W.parameterBlockCLM j p) (Fin.append (wordEndpointPair e j) (W.auxBlockCLM j v)) := by
  ext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [sysInputCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Fin.addCases_left, firstBlockCLM_append, Fin.append_left]
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) l
    · simp only [sysInputCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Fin.addCases_right, Fin.addCases_left,
        lastBlockCLM_append, firstBlockCLM_append, wordPairCLM_apply, Fin.append_right, Fin.append_left]
    · simp only [sysInputCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Fin.addCases_right, lastBlockCLM_append,
        Fin.append_right]

theorem ambientInputCLM_append_append (j : Fin k)
    (p : Space W.parameters) (e : Space (2 * k)) (v : Space W.auxiliary) :
    W.ambientInputCLM j (Fin.append (Fin.append p e) v) =
      Fin.append (Fin.append (W.parameterBlockCLM j p) (wordEndpointPair e j)) (W.auxBlockCLM j v) := by
  rw [W.ambientInputCLM_apply_append, W.graphInputCLM_apply_append]

abbrev MarginIndex : Type := Σ j : Fin k, Fin (W.system j).system.marginCount
def marginCount : ℕ := Fintype.card W.MarginIndex
def marginEquiv : Fin W.marginCount ≃ W.MarginIndex := (Fintype.equivFin W.MarginIndex).symm

def wordSystemDomain : Set (Space (W.parameters + (2 * k + W.auxiliary))) :=
  { z | ∀ j : Fin k, W.sysInputCLM j z ∈ (W.system j).system.domain }

theorem wordSystemDomain_open : IsOpen W.wordSystemDomain := by
  have : W.wordSystemDomain = ⋂ j : Fin k, (W.sysInputCLM j) ⁻¹' (W.system j).system.domain := by
    ext z; simp [wordSystemDomain]
  rw [this]
  exact isOpen_iInter_of_finite fun j => (W.system j).system.domain_open.preimage (W.sysInputCLM j).continuous

def wordSystemEquation (z : Space (W.parameters + (2 * k + W.auxiliary))) : Space (k + W.auxiliary) :=
  Fin.append
    (fun j : Fin k => (W.system j).system.equation (W.sysInputCLM j z) 0)
    (W.mkAux fun j => fun l => (W.system j).system.equation (W.sysInputCLM j z) (Fin.natAdd 1 l))

theorem wordSystemEquation_analytic : AnalyticOnNhd ℝ W.wordSystemEquation W.wordSystemDomain := by
  apply AnalyticOnNhd.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun m => ?_) i
  · simp only [wordSystemEquation, Fin.append_left]
    have hcomp : AnalyticOnNhd ℝ (fun z => (W.system j).system.equation (W.sysInputCLM j z) 0)
        ((W.sysInputCLM j) ⁻¹' (W.system j).system.domain) := by
      have h1 := (ContinuousLinearMap.proj (R := ℝ) 0 : Space (1 + (W.system j).auxiliary) →L[ℝ] ℝ).comp_analyticOnNhd
        ((W.system j).system.equation_analytic.comp
          ((W.sysInputCLM j).analyticOnNhd ((W.sysInputCLM j) ⁻¹' (W.system j).system.domain))
          fun _ h => h)
      convert h1 using 1
      rfl
    exact hcomp.mono fun z hz => hz j
  · simp only [wordSystemEquation, Fin.append_right, mkAux]
    let j := (W.auxEquiv m).1
    let l := (W.auxEquiv m).2
    have hcomp : AnalyticOnNhd ℝ (fun z => (W.system j).system.equation (W.sysInputCLM j z) (Fin.natAdd 1 l))
        ((W.sysInputCLM j) ⁻¹' (W.system j).system.domain) := by
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd 1 l) : Space (1 + (W.system j).auxiliary) →L[ℝ] ℝ).comp_analyticOnNhd
        ((W.system j).system.equation_analytic.comp
          ((W.sysInputCLM j).analyticOnNhd ((W.sysInputCLM j) ⁻¹' (W.system j).system.domain))
          fun _ h => h)
      convert h1 using 1
      rfl
    exact hcomp.mono fun z hz => hz j

def wordSystemMargin (m : Fin W.marginCount) (z : Space (W.parameters + (2 * k + W.auxiliary))) : ℝ :=
  (W.system (W.marginEquiv m).1).system.margin (W.marginEquiv m).2 (W.sysInputCLM (W.marginEquiv m).1 z)

theorem wordSystemMargin_analytic (m : Fin W.marginCount) :
    AnalyticOnNhd ℝ (W.wordSystemMargin m) W.wordSystemDomain := by
  let j := (W.marginEquiv m).1
  have hcomp : AnalyticOnNhd ℝ (fun z => (W.system j).system.margin (W.marginEquiv m).2 (W.sysInputCLM j z))
      ((W.sysInputCLM j) ⁻¹' (W.system j).system.domain) :=
    ((W.system j).system.margin_analytic (W.marginEquiv m).2).comp
      ((W.sysInputCLM j).analyticOnNhd ((W.sysInputCLM j) ⁻¹' (W.system j).system.domain))
      fun _ h => h
  exact hcomp.mono fun z hz => hz j

theorem wordSystemMargin_positive (z : Space (W.parameters + (2 * k + W.auxiliary)))
    (hz : z ∈ W.wordSystemDomain) (m : Fin W.marginCount) :
    0 < W.wordSystemMargin m z :=
  (W.system (W.marginEquiv m).1).system.margin_positive _ (hz (W.marginEquiv m).1) _

theorem wordSystem_positive_margin_complete
    (z : ℕ → Space (W.parameters + (2 * k + W.auxiliary)))
    (b : Space (W.parameters + (2 * k + W.auxiliary)))
    (hz : ∀ n, z n ∈ W.wordSystemDomain) (hlim : Tendsto z atTop (𝓝 b))
    (hmar : ∀ m, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ W.wordSystemMargin m (z n)) :
    b ∈ W.wordSystemDomain := by
  intro j
  apply (W.system j).system.positive_margin_complete (fun n => W.sysInputCLM j (z n)) (W.sysInputCLM j b)
  · intro n; exact hz n j
  · exact (W.sysInputCLM j).continuous.continuousAt.tendsto.comp hlim
  · intro l
    have hm := hmar (W.marginEquiv.symm ⟨j, l⟩)
    obtain ⟨c, hc, hcn⟩ := hm
    refine ⟨c, hc, fun n => ?_⟩
    have hval := hcn n
    let G : W.MarginIndex → ℝ := fun p => (W.system p.1).system.margin p.2 (W.sysInputCLM p.1 (z n))
    have hG : W.wordSystemMargin (W.marginEquiv.symm ⟨j, l⟩) (z n) = G (W.marginEquiv (W.marginEquiv.symm ⟨j, l⟩)) := rfl
    rw [hG, W.marginEquiv.apply_symm_apply] at hval
    exact hval

def wordSystem : OpenSystem W.parameters (2 * k + W.auxiliary) (k + W.auxiliary) where
  domain := W.wordSystemDomain
  domain_open := W.wordSystemDomain_open
  equation := W.wordSystemEquation
  equation_analytic := W.wordSystemEquation_analytic
  marginCount := W.marginCount
  margin := W.wordSystemMargin
  margin_analytic := W.wordSystemMargin_analytic
  margin_positive := W.wordSystemMargin_positive
  positive_margin_complete := W.wordSystem_positive_margin_complete

theorem cyclicNext_ne {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : cyclicNext j ≠ j := by
  intro h
  have he : (cyclicNext j).val = j.val := congrArg Fin.val h
  dsimp [cyclicNext] at he
  by_cases hlt : j.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at he
    omega
  · have heq : j.val + 1 = k := by omega
    rw [heq, Nat.mod_self] at he
    omega

def endpointPairCoord (j : Fin k) (m : Fin 4) : Fin (2 * k) :=
  match m with
  | 0 => ⟨2 * j.val, by omega⟩
  | 1 => ⟨2 * j.val + 1, by omega⟩
  | 2 => ⟨2 * (cyclicNext j).val, by have := (cyclicNext j).isLt; omega⟩
  | 3 => ⟨2 * (cyclicNext j).val + 1, by have := (cyclicNext j).isLt; omega⟩

def coordMap (j : Fin k) :
    Fin ((W.letter j).parameterCount + (4 + (W.system j).auxiliary)) →
      Fin (W.parameters + (2 * k + W.auxiliary)) :=
  Fin.addCases
    (fun l => Fin.castAdd (2 * k + W.auxiliary) (W.paramEquiv.symm ⟨j, l⟩))
    (Fin.addCases
      (fun m => Fin.natAdd W.parameters (Fin.castAdd W.auxiliary (endpointPairCoord j m)))
      (fun m => Fin.natAdd W.parameters (Fin.natAdd (2 * k) (W.auxEquiv.symm ⟨j, m⟩))))

@[simp] theorem coordMap_param (j : Fin k) (l : Fin (W.letter j).parameterCount) :
    W.coordMap j (Fin.castAdd (4 + (W.system j).auxiliary) l) =
      Fin.castAdd (2 * k + W.auxiliary) (W.paramEquiv.symm ⟨j, l⟩) := by
  simp [coordMap]

@[simp] theorem coordMap_endpoint (j : Fin k) (m : Fin 4) :
    W.coordMap j (Fin.natAdd (W.letter j).parameterCount (Fin.castAdd (W.system j).auxiliary m)) =
      Fin.natAdd W.parameters (Fin.castAdd W.auxiliary (endpointPairCoord j m)) := by
  simp [coordMap]

@[simp] theorem coordMap_aux (j : Fin k) (m : Fin (W.system j).auxiliary) :
    W.coordMap j (Fin.natAdd (W.letter j).parameterCount (Fin.natAdd 4 m)) =
      Fin.natAdd W.parameters (Fin.natAdd (2 * k) (W.auxEquiv.symm ⟨j, m⟩)) := by
  simp [coordMap]

theorem coordMap_injective (hk : 2 ≤ k) (j : Fin k) :
    Function.Injective (W.coordMap j) := by
  intro i1 i2
  refine Fin.addCases (fun l1 => ?_) (fun l1 => ?_) i1
  · refine Fin.addCases (fun l2 => ?_) (fun l2 => ?_) i2
    · intro h
      simp only [coordMap_param] at h
      have he : (W.paramEquiv.symm ⟨j, l1⟩).val = (W.paramEquiv.symm ⟨j, l2⟩).val := by simpa using congrArg Fin.val h
      have h1 : W.paramEquiv.symm ⟨j, l1⟩ = W.paramEquiv.symm ⟨j, l2⟩ := Fin.ext he
      have h2 := W.paramEquiv.symm.injective h1
      have h3 : l1 = l2 := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
      rw [h3]
    · refine Fin.addCases (fun m2 => ?_) (fun m2 => ?_) l2
      · intro h
        simp only [coordMap_param, coordMap_endpoint] at h
        have he : (W.paramEquiv.symm ⟨j, l1⟩).val = W.parameters + (endpointPairCoord j m2).val := by simpa using congrArg Fin.val h
        have hlt := (W.paramEquiv.symm ⟨j, l1⟩).isLt
        omega
      · intro h
        simp only [coordMap_param, coordMap_aux] at h
        have he : (W.paramEquiv.symm ⟨j, l1⟩).val = W.parameters + (2 * k + (W.auxEquiv.symm ⟨j, m2⟩).val) := by simpa using congrArg Fin.val h
        have hlt := (W.paramEquiv.symm ⟨j, l1⟩).isLt
        omega
  · refine Fin.addCases (fun m1 => ?_) (fun m1 => ?_) l1
    · refine Fin.addCases (fun l2 => ?_) (fun l2 => ?_) i2
      · intro h
        simp only [coordMap_endpoint, coordMap_param] at h
        have he : W.parameters + (endpointPairCoord j m1).val = (W.paramEquiv.symm ⟨j, l2⟩).val := by simpa using congrArg Fin.val h
        have hlt := (W.paramEquiv.symm ⟨j, l2⟩).isLt
        omega
      · refine Fin.addCases (fun m2 => ?_) (fun m2 => ?_) l2
        · intro h
          simp only [coordMap_endpoint] at h
          have he : (endpointPairCoord j m1).val = (endpointPairCoord j m2).val := by simpa using congrArg Fin.val h
          have h1 : endpointPairCoord j m1 = endpointPairCoord j m2 := Fin.ext he
          fin_cases m1 <;> fin_cases m2 <;>
            try { rfl } <;>
            { exfalso
              have hne := cyclicNext_ne hk j
              have hne' : (cyclicNext j).val ≠ j.val := fun h => hne (Fin.ext h)
              revert he
              dsimp [endpointPairCoord]
              omega }
        · intro h
          simp only [coordMap_endpoint, coordMap_aux] at h
          have he : (endpointPairCoord j m1).val = 2 * k + (W.auxEquiv.symm ⟨j, m2⟩).val := by simpa using congrArg Fin.val h
          have hlt := (endpointPairCoord j m1).isLt
          omega
    · refine Fin.addCases (fun l2 => ?_) (fun l2 => ?_) i2
      · intro h
        simp only [coordMap_aux, coordMap_param] at h
        have he : W.parameters + (2 * k + (W.auxEquiv.symm ⟨j, m1⟩).val) = (W.paramEquiv.symm ⟨j, l2⟩).val := by simpa using congrArg Fin.val h
        have hlt := (W.paramEquiv.symm ⟨j, l2⟩).isLt
        omega
      · refine Fin.addCases (fun m2 => ?_) (fun m2 => ?_) l2
        · intro h
          simp only [coordMap_aux, coordMap_endpoint] at h
          have he : 2 * k + (W.auxEquiv.symm ⟨j, m1⟩).val = (endpointPairCoord j m2).val := by simpa using congrArg Fin.val h
          have hlt := (endpointPairCoord j m2).isLt
          omega
        · intro h
          simp only [coordMap_aux] at h
          have he : (W.auxEquiv.symm ⟨j, m1⟩).val = (W.auxEquiv.symm ⟨j, m2⟩).val := by simpa using congrArg Fin.val h
          have h1 : W.auxEquiv.symm ⟨j, m1⟩ = W.auxEquiv.symm ⟨j, m2⟩ := Fin.ext he
          have h2 := W.auxEquiv.symm.injective h1
          have h3 : m1 = m2 := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
          rw [h3]

def coordEmbedding (hk : 2 ≤ k) (j : Fin k) :
    Fin ((W.letter j).parameterCount + (4 + (W.system j).auxiliary)) ↪
      Fin (W.parameters + (2 * k + W.auxiliary)) where
  toFun := W.coordMap j
  inj' := W.coordMap_injective hk j

@[simp] theorem coordEmbedding_apply (hk : 2 ≤ k) (j : Fin k)
    (i : Fin ((W.letter j).parameterCount + (4 + (W.system j).auxiliary))) :
    W.coordEmbedding hk j i = W.coordMap j i := rfl

theorem sysInputCLM_apply_coord (j : Fin k)
    (z : Space (W.parameters + (2 * k + W.auxiliary)))
    (i : Fin ((W.letter j).parameterCount + (4 + (W.system j).auxiliary))) :
    W.sysInputCLM j z i = z (W.coordMap j i) := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp [sysInputCLM, parameterBlockCLM, firstBlockCLM]
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) l
    · fin_cases m <;>
        simp [sysInputCLM, endpointPairCoord, wordPairCLM, wordPairLinear,
          wordEndpointPair, endpointPair, wordEndpoint, firstBlockCLM, lastBlockCLM]
    · simp [sysInputCLM, auxBlockCLM, lastBlockCLM]

abbrev CallIndex : Type := Σ j : Fin k, Fin (W.system j).terminal.callCount
def wordCallCount : ℕ := Fintype.card W.CallIndex
def callEquiv : Fin W.wordCallCount ≃ W.CallIndex := (Fintype.equivFin W.CallIndex).symm

def callAt (hk : 2 ≤ k) (p : W.CallIndex) :
    PrimitiveCall (W.parameters + (2 * k + W.auxiliary)) where
  argumentCount := ((W.system p.1).terminal.call p.2).argumentCount
  primitive := ((W.system p.1).terminal.call p.2).primitive
  slot := ((W.system p.1).terminal.call p.2).slot.trans (W.coordEmbedding hk p.1)

def wordCalls (hk : 2 ≤ k) (c : Fin W.wordCallCount) :
    PrimitiveCall (W.parameters + (2 * k + W.auxiliary)) :=
  W.callAt hk (W.callEquiv c)

theorem eval_primitive_lift (hk : 2 ≤ k) (j : Fin k) (c : Fin (W.system j).terminal.callCount)
    (p : W.CallIndex) (hp : p = ⟨j, c⟩)
    (harg : ((W.system j).terminal.call c).argumentCount = (W.callAt hk p).argumentCount)
    (word : List (Fin ((W.system j).terminal.call c).argumentCount))
    (z : Space (W.parameters + (2 * k + W.auxiliary))) :
    independentJet (word.map (Fin.cast harg)) (W.callAt hk p).primitive.kernel.transfer
        ((W.callAt hk p).arguments z) =
      independentJet word ((W.system j).terminal.call c).primitive.kernel.transfer
        (((W.system j).terminal.call c).arguments (W.sysInputCLM j z)) := by
  subst hp
  have hmap : word.map (Fin.cast harg) = word := by
    induction word with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons, ih]
        exact congrArg (· :: as) (Fin.ext rfl)
  have heq : (W.callAt hk ⟨j, c⟩).arguments z =
      ((W.system j).terminal.call c).arguments (W.sysInputCLM j z) := by
    ext l
    simp only [PrimitiveCall.arguments, callAt]
    exact (W.sysInputCLM_apply_coord j z (((W.system j).terminal.call c).slot l)).symm
  have hprim : (W.callAt hk ⟨j, c⟩).primitive = ((W.system j).terminal.call c).primitive := rfl
  rw [hmap, heq, hprim]
  rfl

theorem regularAt_primitive_lift (hk : 2 ≤ k) (j : Fin k) (c : Fin (W.system j).terminal.callCount)
    (p : W.CallIndex) (hp : p = ⟨j, c⟩)
    (z : Space (W.parameters + (2 * k + W.auxiliary))) :
    (W.callAt hk p).arguments z ∈ (W.callAt hk p).primitive.kernel.domain ↔
      ((W.system j).terminal.call c).arguments (W.sysInputCLM j z) ∈
        ((W.system j).terminal.call c).primitive.kernel.domain := by
  subst hp
  have heq : (W.callAt hk ⟨j, c⟩).arguments z =
      ((W.system j).terminal.call c).arguments (W.sysInputCLM j z) := by
    ext l
    simp only [PrimitiveCall.arguments, callAt]
    exact (W.sysInputCLM_apply_coord j z (((W.system j).terminal.call c).slot l)).symm
  have hprim : (W.callAt hk ⟨j, c⟩).primitive = ((W.system j).terminal.call c).primitive := rfl
  rw [heq, hprim]
  rfl

def liftCoeff (hk : 2 ≤ k) (j : Fin k)
    (a : Space ((W.letter j).parameterCount + (4 + (W.system j).auxiliary))) :
    Space (W.parameters + (2 * k + W.auxiliary)) :=
  ∑ i, a i • Pi.single (W.coordEmbedding hk j i) (1 : ℝ)

theorem eval_liftCoeff (hk : 2 ≤ k) (j : Fin k)
    (a : Space ((W.letter j).parameterCount + (4 + (W.system j).auxiliary)))
    (z : Space (W.parameters + (2 * k + W.auxiliary))) :
    (∑ m, (W.liftCoeff hk j a) m * z m) = ∑ i, a i * (W.sysInputCLM j z) i := by
  simp only [liftCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (W.coordEmbedding hk j i)]
  · simp [Pi.single_eq_same, ← W.sysInputCLM_apply_coord j z i]
  · intro b _ hb
    have hb' : b ≠ W.coordMap j i := by simpa using hb
    simp [Pi.single_eq_of_ne hb']
  · simp

def liftExpr (hk : 2 ≤ k) (j : Fin k) :
    TerminalExpression (W.system j).terminal.call → TerminalExpression (W.wordCalls hk)
  | .constant c => .constant c
  | .coordinate i => .coordinate (W.coordEmbedding hk j i)
  | .primitive c word =>
      let c' : Fin W.wordCallCount := W.callEquiv.symm ⟨j, c⟩
      have harg : ((W.system j).terminal.call c).argumentCount = (W.wordCalls hk c').argumentCount := by
        dsimp [wordCalls, callAt]
        rw [W.callEquiv.apply_symm_apply]
      .primitive c' (word.map (Fin.cast harg))
  | .affineExponential c a => .affineExponential c (W.liftCoeff hk j a)
  | .rationalPower i q => .rationalPower (W.coordEmbedding hk j i) q
  | .add f g => .add (liftExpr hk j f) (liftExpr hk j g)
  | .mul f g => .mul (liftExpr hk j f) (liftExpr hk j g)
  | .inv f => .inv (liftExpr hk j f)
  | .analytic a op args => .analytic a op (fun l => liftExpr hk j (args l))

theorem eval_liftExpr (hk : 2 ≤ k) (j : Fin k)
    (E : TerminalExpression (W.system j).terminal.call)
    (z : Space (W.parameters + (2 * k + W.auxiliary))) :
    (W.liftExpr hk j E).eval z = E.eval (W.sysInputCLM j z) := by
  induction E with
  | constant c => rfl
  | coordinate i =>
      simp only [liftExpr, TerminalExpression.eval]
      exact (W.sysInputCLM_apply_coord j z i).symm
  | primitive c word =>
      simp only [liftExpr, TerminalExpression.eval]
      exact W.eval_primitive_lift hk j c (W.callEquiv (W.callEquiv.symm ⟨j, c⟩))
        (W.callEquiv.apply_symm_apply ⟨j, c⟩) (by rw [W.callEquiv.apply_symm_apply]; rfl) word z
  | affineExponential c a =>
      simp only [liftExpr, TerminalExpression.eval]
      congr 1
      rw [W.eval_liftCoeff hk j a z]
  | rationalPower i q =>
      simp only [liftExpr, TerminalExpression.eval, coordEmbedding_apply]
      rw [W.sysInputCLM_apply_coord j z i]
  | add f g ihf ihg =>
      simp only [liftExpr, TerminalExpression.eval, ihf, ihg]
  | mul f g ihf ihg =>
      simp only [liftExpr, TerminalExpression.eval, ihf, ihg]
  | inv f ihf =>
      simp only [liftExpr, TerminalExpression.eval, ihf]
  | analytic a op args ih =>
      simp only [liftExpr, TerminalExpression.eval]
      congr 1
      ext l
      exact ih l

theorem regularAt_liftExpr (hk : 2 ≤ k) (j : Fin k)
    (E : TerminalExpression (W.system j).terminal.call)
    (z : Space (W.parameters + (2 * k + W.auxiliary))) :
    (W.liftExpr hk j E).RegularAt z ↔ E.RegularAt (W.sysInputCLM j z) := by
  induction E with
  | constant c => rfl
  | coordinate i => rfl
  | primitive c word =>
      simp only [liftExpr, TerminalExpression.RegularAt]
      exact W.regularAt_primitive_lift hk j c (W.callEquiv (W.callEquiv.symm ⟨j, c⟩))
        (W.callEquiv.apply_symm_apply ⟨j, c⟩) z
  | affineExponential c a => rfl
  | rationalPower i q =>
      simp only [liftExpr, TerminalExpression.RegularAt, coordEmbedding_apply]
      rw [W.sysInputCLM_apply_coord j z i]
  | add f g ihf ihg =>
      simp only [liftExpr, TerminalExpression.RegularAt, ihf, ihg]
  | mul f g ihf ihg =>
      simp only [liftExpr, TerminalExpression.RegularAt, ihf, ihg]
  | inv f ihf =>
      simp only [liftExpr, TerminalExpression.RegularAt, ihf]
      rw [W.eval_liftExpr hk j f z]
  | analytic a op args ih =>
      simp only [liftExpr, TerminalExpression.RegularAt]
      have heq : (fun l => (W.liftExpr hk j (args l)).eval z) =
          fun l => (args l).eval (W.sysInputCLM j z) := by
        ext l; exact W.eval_liftExpr hk j (args l) z
      rw [heq]
      simp only [ih]

def wordTerminal (hk : 2 ≤ k) : TerminalSystem W.wordSystem where
  callCount := W.wordCallCount
  call := W.wordCalls hk
  equation := Fin.addCases
    (fun j => W.liftExpr hk j ((W.system j).terminal.equation 0))
    (fun m => W.liftExpr hk (W.auxEquiv m).1
      ((W.system (W.auxEquiv m).1).terminal.equation (Fin.natAdd 1 (W.auxEquiv m).2)))
  margin := fun m => W.liftExpr hk (W.marginEquiv m).1
    ((W.system (W.marginEquiv m).1).terminal.margin (W.marginEquiv m).2)
  equation_identity := by
    intro z hz
    ext i
    refine Fin.addCases (fun j => ?_) (fun m => ?_) i
    · simp only [wordSystem, wordSystemEquation, Fin.append_left, Fin.addCases_left]
      rw [W.eval_liftExpr hk j _ z]
      have hzj : W.sysInputCLM j z ∈ (W.system j).system.domain := hz j
      rw [(W.system j).terminal.equation_identity _ hzj]
    · simp only [wordSystem, wordSystemEquation, Fin.append_right, Fin.addCases_right, mkAux]
      let j := (W.auxEquiv m).1
      let l := (W.auxEquiv m).2
      rw [W.eval_liftExpr hk j _ z]
      have hzj : W.sysInputCLM j z ∈ (W.system j).system.domain := hz j
      rw [(W.system j).terminal.equation_identity _ hzj]
  margin_identity := by
    intro z hz m
    simp only [wordSystem, wordSystemMargin]
    let j := (W.marginEquiv m).1
    let l := (W.marginEquiv m).2
    rw [W.eval_liftExpr hk j _ z]
    have hzj : W.sysInputCLM j z ∈ (W.system j).system.domain := hz j
    rw [(W.system j).terminal.margin_identity _ hzj]
  equation_regular := by
    intro z hz i
    refine Fin.addCases (fun j => ?_) (fun m => ?_) i
    · simp only [Fin.addCases_left]
      rw [W.regularAt_liftExpr hk j _ z]
      have hzj : W.sysInputCLM j z ∈ (W.system j).system.domain := hz j
      exact (W.system j).terminal.equation_regular _ hzj 0
    · simp only [Fin.addCases_right]
      let j := (W.auxEquiv m).1
      let l := (W.auxEquiv m).2
      rw [W.regularAt_liftExpr hk j _ z]
      have hzj : W.sysInputCLM j z ∈ (W.system j).system.domain := hz j
      exact (W.system j).terminal.equation_regular _ hzj (Fin.natAdd 1 l)
  margin_regular := by
    intro z hz m
    let j := (W.marginEquiv m).1
    let l := (W.marginEquiv m).2
    rw [W.regularAt_liftExpr hk j _ z]
    have hzj : W.sysInputCLM j z ∈ (W.system j).system.domain := hz j
    exact (W.system j).terminal.margin_regular _ hzj l

theorem output_identity (p : Space W.parameters) (e : Space (2 * k))
    (hpe : Fin.append p e ∈ W.wordGraph.base) (j : Fin k) :
    W.wordGraph.branch (Fin.append p e) (W.outputSlot j) =
      (W.letter j).presentation.outputCoordinate
        (Fin.append (W.parameterBlockCLM j p) (wordEndpointPair e j)) := by
  have hj : W.graphInputCLM j (Fin.append p e) ∈ (W.system j).graph.base := hpe j
  have hout := (W.system j).output_identity (W.graphInputCLM j (Fin.append p e)) hj
  rw [W.graphInputCLM_apply_append] at hout
  have hbr : W.wordGraph.branch (Fin.append p e) (W.outputSlot j) =
      (W.system j).graph.branch (W.graphInputCLM j (Fin.append p e)) (W.system j).outputSlot := by
    simp [wordGraph, wordGraphBranch]
  rw [hbr, W.graphInputCLM_apply_append]
  exact hout

theorem base_admissible (p : Space W.parameters) (e : Space (2 * k))
    (hpe : Fin.append p e ∈ W.wordGraph.base) (j : Fin k) :
    Fin.append (W.parameterBlockCLM j p) (wordEndpointPair e j) ∈
      (W.letter j).presentation.arguments.base := by
  have hj : W.graphInputCLM j (Fin.append p e) ∈ (W.system j).graph.base := hpe j
  rw [W.graphInputCLM_apply_append] at hj
  rw [← (W.system j).base]
  exact hj

theorem argument_identity (p : Space W.parameters) (e : Space (2 * k))
    (hpe : Fin.append p e ∈ W.wordGraph.base) (j : Fin k) :
    (fun l => W.wordGraph.branch (Fin.append p e) (W.argumentSlot j l)) =
      (W.letter j).presentation.arguments.branch
        (Fin.append (W.parameterBlockCLM j p) (wordEndpointPair e j)) := by
  have hj : W.graphInputCLM j (Fin.append p e) ∈ (W.system j).graph.base := hpe j
  have harg := (W.system j).argument_identity (W.graphInputCLM j (Fin.append p e)) hj
  rw [W.graphInputCLM_apply_append] at harg
  ext l
  have hbr : W.wordGraph.branch (Fin.append p e) (W.argumentSlot j l) =
      (W.system j).graph.branch (W.graphInputCLM j (Fin.append p e)) ((W.system j).argumentSlot l) := by
    simp [wordGraph, wordGraphBranch]
  rw [hbr, W.graphInputCLM_apply_append]
  exact congrFun harg l

def compileWordMatchingSystem (hk : 2 ≤ k) : WordMatchingSystem where
  links := k
  nonempty := lt_of_lt_of_le (by decide : 0 < 2) hk
  letter := W.letter
  parameters := W.parameters
  auxiliary := W.auxiliary
  parameter := W.parameter
  parameterBlock := W.parameterBlockCLM
  parameter_identity := W.parameterBlock_parameter
  graph := W.wordGraph
  argumentSlot := W.argumentSlot
  outputSlot := W.outputSlot
  output_identity := W.output_identity
  base_admissible := W.base_admissible
  argument_identity := W.argument_identity
  system := W.wordSystem
  terminal := W.wordTerminal hk
  domain_graph := by
    intro p e v hz j
    rw [W.ambientInputCLM_append_append]
    have hzj : W.sysInputCLM j (Fin.append p (Fin.append e v)) ∈ (W.system j).system.domain := hz j
    rw [W.sysInputCLM_apply_append] at hzj
    exact (W.system j).domain_graph _ _ _ hzj
  equations := by
    intro p e v hz
    ext i
    refine Fin.addCases (fun j => ?_) (fun m => ?_) i
    · simp only [wordSystem, wordSystemEquation, Fin.append_left]
      have hzj : W.sysInputCLM j (Fin.append p (Fin.append e v)) ∈ (W.system j).system.domain := hz j
      rw [W.sysInputCLM_apply_append] at hzj
      rw [W.sysInputCLM_apply_append]
      rw [(W.system j).equations (W.parameterBlockCLM j p) (wordEndpointPair e j) (W.auxBlockCLM j v) hzj]
      have h0 : (0 : Fin (1 + (W.system j).auxiliary)) = Fin.castAdd (W.system j).auxiliary 0 := rfl
      rw [h0, Fin.append_left]
      dsimp
    · simp only [wordSystem, wordSystemEquation, Fin.append_right, mkAux, wordGraph]
      let j := (W.auxEquiv m).1
      let l := (W.auxEquiv m).2
      have hzj : W.sysInputCLM j (Fin.append p (Fin.append e v)) ∈ (W.system j).system.domain := hz j
      rw [W.sysInputCLM_apply_append] at hzj
      rw [W.sysInputCLM_apply_append]
      rw [(W.system j).equations (W.parameterBlockCLM j p) (wordEndpointPair e j) (W.auxBlockCLM j v) hzj]
      rw [Fin.append_right]
      change (W.system j).graph.equation
        (Fin.append (Fin.append (W.parameterBlockCLM j p) (wordEndpointPair e j)) (W.auxBlockCLM j v)) l =
        (W.system j).graph.equation (W.ambientInputCLM j (Fin.append (Fin.append p e) v)) l
      rw [W.ambientInputCLM_append_append]

end LetterWordData

end Hilbert16.MatchingWords

