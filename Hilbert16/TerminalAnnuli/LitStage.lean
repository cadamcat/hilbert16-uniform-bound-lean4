import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Diagonal stages of regular graphs

A stage adds new coordinates `w_k`, each tied to the base point and the old
graph coordinates by `φ_k (w_k) = ψ_k (x, y)`. Here `φ_k` is the identity
(an explicit coordinate) or `w ↦ exp (c w)` with `c ≠ 0` (a logarithm,
`w = log ψ / c`, defined where `ψ > 0`). The derivative in the new graph
coordinates is block triangular with invertible diagonal blocks, so the stage
is again a regular graph, locally unique on its ambient set.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The tie of a stage coordinate: explicit or exponential. -/
def stagePhi : Option ℝ → ℝ → ℝ
  | none, w => w
  | some c, w => Real.exp (c * w)

/-- The inverse tie. -/
def stageInv : Option ℝ → ℝ → ℝ
  | none, t => t
  | some c, t => Real.log t / c

/-- Where the inverse tie is defined. -/
def stageRange : Option ℝ → Set ℝ
  | none => univ
  | some _ => Ioi 0

/-- The derivative of the tie. -/
def stageDeriv : Option ℝ → ℝ → ℝ
  | none, _ => 1
  | some c, w => c * Real.exp (c * w)

/-- Admissible ties: exponential rates are nonzero. -/
def StageOK (κ : Option ℝ) : Prop := ∀ c, κ = some c → c ≠ 0

theorem stageRange_open (κ : Option ℝ) : IsOpen (stageRange κ) := by
  cases κ with
  | none => exact isOpen_univ
  | some c => exact isOpen_Ioi

theorem stagePhi_inv {κ : Option ℝ} (hκ : StageOK κ) {t : ℝ} (ht : t ∈ stageRange κ) :
    stagePhi κ (stageInv κ t) = t := by
  cases κ with
  | none => rfl
  | some c =>
      have hc := hκ c rfl
      have ht' : 0 < t := ht
      simp only [stagePhi, stageInv]
      rw [mul_div_cancel₀ _ hc, Real.exp_log ht']

theorem stagePhi_injective {κ : Option ℝ} (hκ : StageOK κ) : Function.Injective (stagePhi κ) := by
  cases κ with
  | none => exact fun _ _ h => h
  | some c =>
      have hc := hκ c rfl
      intro u v h
      have h' : c * u = c * v := Real.exp_injective h
      exact mul_left_cancel₀ hc h'

theorem hasDerivAt_stagePhi (κ : Option ℝ) (w : ℝ) :
    HasDerivAt (stagePhi κ) (stageDeriv κ w) w := by
  cases κ with
  | none => exact hasDerivAt_id w
  | some c =>
      have h : HasDerivAt (fun w : ℝ => c * w) c w := by
        simpa using (hasDerivAt_id w).const_mul c
      show HasDerivAt (fun w => Real.exp (c * w)) (c * Real.exp (c * w)) w
      rw [mul_comm]
      exact h.exp

theorem stageDeriv_ne {κ : Option ℝ} (hκ : StageOK κ) (w : ℝ) : stageDeriv κ w ≠ 0 := by
  cases κ with
  | none => exact one_ne_zero
  | some c => exact mul_ne_zero (hκ c rfl) (Real.exp_pos _).ne'

theorem stagePhi_analytic (κ : Option ℝ) (w : ℝ) : AnalyticAt ℝ (stagePhi κ) w := by
  cases κ with
  | none => exact analyticAt_id
  | some c => exact (analyticAt_const.mul analyticAt_id).rexp'

theorem stageInv_analytic {κ : Option ℝ} (hκ : StageOK κ) {t : ℝ} (ht : t ∈ stageRange κ) :
    AnalyticAt ℝ (stageInv κ) t := by
  cases κ with
  | none => exact analyticAt_id
  | some c =>
      show AnalyticAt ℝ (fun t => Real.log t / c) t
      exact (analyticAt_log (show 0 < t from ht)).div analyticAt_const (hκ c rfl)

/-- The old block of a stage point. -/
def stageOld (n h m : ℕ) : Space (n + (h + m)) →L[ℝ] Space (n + h) :=
  RegularGraph.prodIn1 n h m

/-- The new block of a stage point. -/
def stageNew (n h m : ℕ) : Space (n + (h + m)) →L[ℝ] Space m :=
  (blk2 h m).comp (blk2 n (h + m))

@[simp] theorem stageOld_append {n h m : ℕ} (x : Space n) (y : Space h) (w : Space m) :
    stageOld n h m (Fin.append x (Fin.append y w)) = Fin.append x y :=
  RegularGraph.prodIn1_append x y w

@[simp] theorem stageNew_append {n h m : ℕ} (x : Space n) (y : Space h) (w : Space m) :
    stageNew n h m (Fin.append x (Fin.append y w)) = w := by
  simp [stageNew]

/-- A stage old-point reads the base block and the old auxiliary block. -/
theorem stageOld_apply {n h m : ℕ} (z : Space (n + (h + m))) (k : Fin (n + h)) :
    stageOld n h m z k = Fin.addCases
      (fun s : Fin n => z (Fin.castAdd (h + m) s))
      (fun w : Fin h => z (Fin.natAdd n (Fin.castAdd m w))) k := by
  induction k using Fin.addCases with
  | left s =>
    simp only [stageOld, RegularGraph.prodIn1]
    rw [pairL_castAdd]
    simp [blk1]
  | right w =>
    simp only [stageOld, RegularGraph.prodIn1]
    rw [pairL_natAdd]
    simp [blk1, blk2]

/-- A stage new-point reads the new auxiliary block. -/
theorem stageNew_apply {n h m : ℕ} (z : Space (n + (h + m))) (i : Fin m) :
    stageNew n h m z i = z (Fin.natAdd n (Fin.natAdd h i)) := by
  simp [stageNew, blk2]

namespace RegularGraph

variable {n h m : ℕ} (G : RegularGraph n h) (kind : Fin m → Option ℝ)
  (U : Set (Space (n + h))) (ψ : Fin m → Space (n + h) → ℝ)

/-- The base of a stage: old base points whose old graph point is in `U` and
whose tie values are in range. -/
def stageBase : Set (Space n) :=
  {x | x ∈ G.base ∧ Fin.append x (G.branch x) ∈ U ∧
    ∀ k, ψ k (Fin.append x (G.branch x)) ∈ stageRange (kind k)}

/-- The new coordinates of a stage branch. -/
def stageValue (x : Space n) : Space m :=
  fun k => stageInv (kind k) (ψ k (Fin.append x (G.branch x)))

theorem graphPoint_analytic {x : Space n} (hx : x ∈ G.base) :
    AnalyticAt ℝ (fun x => Fin.append x (G.branch x)) x := by
  have hp : AnalyticAt ℝ (fun y => (y, G.branch y)) x :=
    analyticAt_id.prod (G.branch_analytic x hx)
  have h := AnalyticAt.comp (g := appendL n h) (f := fun y => (y, G.branch y))
    ((appendL n h).analyticAt _) hp
  exact h.congr (Eventually.of_forall fun y => by simp)

variable {U ψ}

theorem stageBase_open (hU : IsOpen U) (hψ : ∀ k, AnalyticOnNhd ℝ (ψ k) U) :
    IsOpen ((stageBase G) kind U ψ) := by
  set g : Space n → Space (n + h) := fun x => Fin.append x (G.branch x)
  have hg : ContinuousOn g G.base := fun x hx =>
    ((graphPoint_analytic G) hx).continuousAt.continuousWithinAt
  have hS1 : IsOpen (G.base ∩ g ⁻¹' U) := hg.isOpen_inter_preimage G.base_open hU
  have hk : ∀ k, IsOpen ((G.base ∩ g ⁻¹' U) ∩ (fun x => ψ k (g x)) ⁻¹' stageRange (kind k)) := by
    intro k
    have hc : ContinuousOn (fun x => ψ k (g x)) (G.base ∩ g ⁻¹' U) := fun x hx =>
      ((hψ k _ hx.2).comp ((graphPoint_analytic G) hx.1)).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hS1 (stageRange_open _)
  have e : (stageBase G) kind U ψ = (G.base ∩ g ⁻¹' U) ∩
      ⋂ k, ((G.base ∩ g ⁻¹' U) ∩ (fun x => ψ k (g x)) ⁻¹' stageRange (kind k)) := by
    ext x
    simp only [stageBase, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter, g]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun k => ⟨⟨h1, h2⟩, h3 k⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun k => (h3 k).2⟩
  rw [e]
  exact hS1.inter (isOpen_iInter_of_finite hk)

/-- The diagonal stage of a regular graph. -/
def stage (hkind : ∀ k, StageOK (kind k)) (hU : IsOpen U)
    (hψ : ∀ k, AnalyticOnNhd ℝ (ψ k) U) : RegularGraph n (h + m) where
  base := (stageBase G) kind U ψ
  base_open := (stageBase_open G) kind hU hψ
  branch := fun x => Fin.append (G.branch x) ((stageValue G) kind ψ x)
  branch_analytic := fun x hx => by
    have hv : AnalyticAt ℝ ((stageValue G) kind ψ) x := by
      apply analyticAt_pi_iff.mpr
      intro k
      have hψx := AnalyticAt.comp (g := ψ k) (f := fun x => Fin.append x (G.branch x))
        (hψ k _ hx.2.1) ((graphPoint_analytic G) hx.1)
      exact AnalyticAt.comp (g := stageInv (kind k))
        (f := fun x => ψ k (Fin.append x (G.branch x))) (stageInv_analytic (hkind k) (hx.2.2 k)) hψx
    have hp : AnalyticAt ℝ (fun y => (G.branch y, (stageValue G) kind ψ y)) x :=
      (G.branch_analytic x hx.1).prod hv
    have h := AnalyticAt.comp (g := appendL h m) (f := fun y => (G.branch y, (stageValue G) kind ψ y))
      ((appendL h m).analyticAt _) hp
    exact h.congr (Eventually.of_forall fun y => by simp)
  equation := fun z => Fin.append (G.equation (stageOld n h m z))
    (fun k => stagePhi (kind k) (stageNew n h m z k) - ψ k (stageOld n h m z))
  ambient := stageOld n h m ⁻¹' (G.ambient ∩ U)
  ambient_open := (G.ambient_open.inter hU).preimage (stageOld n h m).continuous
  equation_analytic := fun z hz => by
    have hr : AnalyticAt ℝ (fun z => fun k => stagePhi (kind k) (stageNew n h m z k) -
        ψ k (stageOld n h m z)) z := by
      apply analyticAt_pi_iff.mpr
      intro k
      have h1 : AnalyticAt ℝ (fun z => stageNew n h m z k) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp
          (stageNew n h m)).analyticAt z
      exact ((stagePhi_analytic _ _).comp h1).sub
        ((hψ k _ hz.2).comp ((stageOld n h m).analyticAt z))
    have hp : AnalyticAt ℝ (fun z => (G.equation (stageOld n h m z),
        fun k => stagePhi (kind k) (stageNew n h m z k) - ψ k (stageOld n h m z))) z :=
      ((G.equation_analytic _ hz.1).comp ((stageOld n h m).analyticAt z)).prod hr
    have h := AnalyticAt.comp (g := appendL h m) (f := fun z => (G.equation (stageOld n h m z),
        fun k => stagePhi (kind k) (stageNew n h m z k) - ψ k (stageOld n h m z)))
      ((appendL h m).analyticAt _) hp
    exact h.congr (Eventually.of_forall fun y => by simp)
  tied := fun x hx => by
    refine ⟨?_, ?_⟩
    · show stageOld n h m (Fin.append x (Fin.append (G.branch x) ((stageValue G) kind ψ x))) ∈
        G.ambient ∩ U
      rw [stageOld_append]
      exact ⟨(G.tied x hx.1).1, hx.2.1⟩
    · show Fin.append (G.equation (stageOld n h m (Fin.append x
          (Fin.append (G.branch x) ((stageValue G) kind ψ x)))))
        (fun k => stagePhi (kind k) (stageNew n h m (Fin.append x
          (Fin.append (G.branch x) ((stageValue G) kind ψ x))) k) -
          ψ k (stageOld n h m (Fin.append x (Fin.append (G.branch x) ((stageValue G) kind ψ x))))) = 0
      simp only [stageOld_append, stageNew_append, (G.tied x hx.1).2, stageValue,
        stagePhi_inv (hkind _) (hx.2.2 _), sub_self]
      ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  regular := fun x hx => by
    set b := G.branch x
    set w0 := (stageValue G) kind ψ x
    have hga : AnalyticAt ℝ G.equation (Fin.append x b) := G.equation_analytic _ (G.tied x hx.1).1
    have hdg := RegularGraph.hasFDerivAt_slice hga
    set Dg := (fderiv ℝ G.equation (Fin.append x b)).comp (inR n h)
    have hDg : Function.Bijective Dg := by
      have : Dg = fderiv ℝ (fun y => G.equation (Fin.append x y)) b := hdg.fderiv.symm
      rw [this]; exact G.regular x hx.1
    have hdψ : ∀ k, HasFDerivAt (fun y => ψ k (Fin.append x y))
        ((fderiv ℝ (ψ k) (Fin.append x b)).comp (inR n h)) b := fun k =>
      RegularGraph.hasFDerivAt_slice (hψ k (Fin.append x b) hx.2.1)
    set Dψ : Fin m → (Space h →L[ℝ] ℝ) := fun k => (fderiv ℝ (ψ k) (Fin.append x b)).comp (inR n h)
    set T2 : Space (h + m) →L[ℝ] Space m := ContinuousLinearMap.pi fun k =>
      stageDeriv (kind k) (w0 k) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp (blk2 h m)) -
        (Dψ k).comp (blk1 h m)
    have hrows : HasFDerivAt (fun v : Space (h + m) => fun k =>
        stagePhi (kind k) (blk2 h m v k) - ψ k (Fin.append x (blk1 h m v))) T2
        (Fin.append b w0) := by
      apply hasFDerivAt_pi'.mpr
      intro k
      have h1 : HasFDerivAt (fun v : Space (h + m) => stagePhi (kind k) (blk2 h m v k))
          (stageDeriv (kind k) (w0 k) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp (blk2 h m)))
          (Fin.append b w0) := by
        have hp : HasFDerivAt (fun v : Space (h + m) => blk2 h m v k)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp (blk2 h m))
            (Fin.append b w0) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp
            (blk2 h m)).hasFDerivAt
        have hφ : HasDerivAt (stagePhi (kind k)) (stageDeriv (kind k) (w0 k))
            (blk2 h m (Fin.append b w0) k) := by
          rw [blk2_append]; exact hasDerivAt_stagePhi _ _
        exact hφ.comp_hasFDerivAt (Fin.append b w0) hp
      have h2 : HasFDerivAt (fun v : Space (h + m) => ψ k (Fin.append x (blk1 h m v)))
          ((Dψ k).comp (blk1 h m)) (Fin.append b w0) := by
        have hk : HasFDerivAt (fun y => ψ k (Fin.append x y)) (Dψ k)
            (blk1 h m (Fin.append b w0)) := by rw [blk1_append]; exact hdψ k
        exact hk.comp _ (blk1 h m).hasFDerivAt
      refine (h1.sub h2).congr_fderiv ?_
      ext v
      simp [T2]
    have hg1 : HasFDerivAt (fun v : Space (h + m) => G.equation (Fin.append x (blk1 h m v)))
        (Dg.comp (blk1 h m)) (Fin.append b w0) := by
      have hk : HasFDerivAt (fun y => G.equation (Fin.append x y)) Dg
          (blk1 h m (Fin.append b w0)) := by rw [blk1_append]; exact hdg
      exact hk.comp _ (blk1 h m).hasFDerivAt
    have hF : HasFDerivAt (fun v : Space (h + m) => appendL h m
        (G.equation (Fin.append x (blk1 h m v)),
          fun k => stagePhi (kind k) (blk2 h m v k) - ψ k (Fin.append x (blk1 h m v))))
        ((appendL h m).comp ((Dg.comp (blk1 h m)).prod T2)) (Fin.append b w0) :=
      (appendL h m).hasFDerivAt.comp _ (hg1.prodMk hrows)
    have e : (fun v : Space (h + m) => Fin.append (G.equation (stageOld n h m (Fin.append x v)))
        (fun k => stagePhi (kind k) (stageNew n h m (Fin.append x v) k) -
          ψ k (stageOld n h m (Fin.append x v)))) =
        fun v => appendL h m (G.equation (Fin.append x (blk1 h m v)),
          fun k => stagePhi (kind k) (blk2 h m v k) - ψ k (Fin.append x (blk1 h m v))) := by
      funext v
      rw [appendL_apply]
      conv_lhs => rw [← blk_append_eq v, stageOld_append, stageNew_append]
    show Function.Bijective (fderiv ℝ (fun v : Space (h + m) =>
        Fin.append (G.equation (stageOld n h m (Fin.append x v)))
        (fun k => stagePhi (kind k) (stageNew n h m (Fin.append x v) k) -
          ψ k (stageOld n h m (Fin.append x v)))) (Fin.append b w0))
    rw [e, hF.fderiv]
    apply bijective_of_injective_clm
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hu' : Fin.append (Dg (blk1 h m u)) (T2 u) = 0 := by simpa using hu
    obtain ⟨h1, h2⟩ := append_eq_zero hu'
    have hb1 : blk1 h m u = 0 := hDg.1 (by rw [h1, map_zero])
    have hb2 : blk2 h m u = 0 := by
      funext k
      have hk := congrFun h2 k
      simp only [T2, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, hb1, map_zero, sub_zero, smul_eq_mul, Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left (stageDeriv_ne (hkind k) _)
    rw [← blk_append_eq u, hb1, hb2]
    ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  unique := fun x hx v hv hzero => by
    rw [← blk_append_eq v] at hv hzero ⊢
    have hv' : Fin.append x (blk1 h m v) ∈ G.ambient ∩ U := by
      have := hv; simpa using this
    have hz := hzero
    simp only [stageOld_append, stageNew_append] at hz
    obtain ⟨h1, h2⟩ := append_eq_zero hz
    have hy : blk1 h m v = G.branch x := G.unique x hx.1 _ hv'.1 h1
    have hw : blk2 h m v = (stageValue G) kind ψ x := by
      funext k
      have hk := congrFun h2 k
      simp only [Pi.zero_apply, sub_eq_zero, hy] at hk
      apply stagePhi_injective (hkind k)
      rw [hk, stageValue, stagePhi_inv (hkind k) (hx.2.2 k)]
    rw [hy, hw]

theorem stage_branch (hkind : ∀ k, StageOK (kind k)) (hU : IsOpen U)
    (hψ : ∀ k, AnalyticOnNhd ℝ (ψ k) U) (x : Space n) :
    (stage G kind hkind hU hψ).branch x = Fin.append (G.branch x) ((stageValue G) kind ψ x) := rfl

theorem stage_base (hkind : ∀ k, StageOK (kind k)) (hU : IsOpen U)
    (hψ : ∀ k, AnalyticOnNhd ℝ (ψ k) U) :
    (stage G kind hkind hU hψ).base = (stageBase G) kind U ψ := rfl

end RegularGraph

#print axioms RegularGraph.stage

end Hilbert16.TerminalAnnuli
