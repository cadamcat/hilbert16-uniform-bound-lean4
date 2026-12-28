import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Combinators of regular graphs

Regular graphs are pulled back along continuous linear maps of their base,
two regular graphs on the same base form their product, and a regular graph
is extended by a diagonal stage of new coordinates `w`, each tied by
`φ(w) = ψ(x, y)` to the base point and the old graph coordinates, where `φ` is
the identity or an exponential `w ↦ exp (c w)` with `c ≠ 0`. The derivative of
a stage is block triangular with invertible diagonal blocks.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Appending two blocks as a continuous linear map of pairs. -/
def appendL (m k : ℕ) : (Space m × Space k) →L[ℝ] Space (m + k) :=
  ContinuousLinearMap.pi fun i => Fin.addCases
    (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Space m) (Space k)))
    (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Space m) (Space k))) i

@[simp] theorem appendL_apply {m k : ℕ} (u : Space m × Space k) :
    appendL m k u = Fin.append u.1 u.2 := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [appendL]

/-- The second-block inclusion `y ↦ (0, y)`. -/
def inR (n h : ℕ) : Space h →L[ℝ] Space (n + h) :=
  (appendL n h).comp (ContinuousLinearMap.inr ℝ (Space n) (Space h))

@[simp] theorem inR_apply {n h : ℕ} (y : Space h) : inR n h y = Fin.append 0 y := by
  simp [inR]

theorem append_eq_add_inR {n h : ℕ} (x : Space n) (y : Space h) :
    Fin.append x y = Fin.append x 0 + inR n h y := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem hasFDerivAt_append_right {n h : ℕ} (x : Space n) (y : Space h) :
    HasFDerivAt (fun y : Space h => Fin.append x y) (inR n h) y := by
  have : (fun y : Space h => Fin.append x y) = fun y => Fin.append x 0 + inR n h y :=
    funext fun y => append_eq_add_inR x y
  rw [this]
  exact (inR n h).hasFDerivAt.const_add _

/-- A pair of maps into two blocks. -/
def pairL {n m k : ℕ} (A : Space n →L[ℝ] Space m) (B : Space n →L[ℝ] Space k) :
    Space n →L[ℝ] Space (m + k) :=
  (appendL m k).comp (A.prod B)

@[simp] theorem pairL_apply {n m k : ℕ} (A : Space n →L[ℝ] Space m) (B : Space n →L[ℝ] Space k)
    (z : Space n) : pairL A B z = Fin.append (A z) (B z) := by
  simp [pairL]

/-- A paired map reads the first block from its first factor. -/
theorem pairL_castAdd {n m k : ℕ} (A : Space n →L[ℝ] Space m) (B : Space n →L[ℝ] Space k)
    (z : Space n) (s : Fin m) : pairL A B z (Fin.castAdd k s) = A z s := by
  simp [pairL_apply]

/-- A paired map reads the second block from its second factor. -/
theorem pairL_natAdd {n m k : ℕ} (A : Space n →L[ℝ] Space m) (B : Space n →L[ℝ] Space k)
    (z : Space n) (t : Fin k) : pairL A B z (Fin.natAdd m t) = B z t := by
  simp [pairL_apply]

theorem append_injective {m k : ℕ} {a a' : Space m} {b b' : Space k}
    (h : Fin.append a b = Fin.append a' b') : a = a' ∧ b = b' := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · have := congrFun h (Fin.castAdd k i)
    simpa using this
  · have := congrFun h (Fin.natAdd m i)
    simpa using this

theorem append_eq_zero {m k : ℕ} {a : Space m} {b : Space k} (h : Fin.append a b = 0) :
    a = 0 ∧ b = 0 := by
  have h0 : (0 : Space (m + k)) = Fin.append (0 : Space m) (0 : Space k) := by
    ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [h0] at h
  exact append_injective h

/-- An endomorphism of a finite-dimensional space is bijective once injective. -/
theorem bijective_of_injective_clm {k : ℕ} (T : Space k →L[ℝ] Space k)
    (h : Function.Injective T) : Function.Bijective T :=
  ⟨h, LinearMap.injective_iff_surjective.mp h⟩

namespace RegularGraph

/-! ## Pullback -/

/-- The first-block map and the second block, reassembled after a linear map
of the first block. -/
def pullIn {n n' h : ℕ} (π : Space n' →L[ℝ] Space n) : Space (n' + h) →L[ℝ] Space (n + h) :=
  pairL (π.comp (blk1 n' h)) (blk2 n' h)

@[simp] theorem pullIn_append {n n' h : ℕ} (π : Space n' →L[ℝ] Space n) (x : Space n')
    (y : Space h) : pullIn π (Fin.append x y) = Fin.append (π x) y := by
  simp [pullIn]

/-- The pullback of a regular graph along a continuous linear map of its base. -/
def pullback {n n' h : ℕ} (G : RegularGraph n h) (π : Space n' →L[ℝ] Space n) :
    RegularGraph n' h where
  base := π ⁻¹' G.base
  base_open := G.base_open.preimage π.continuous
  branch := fun x => G.branch (π x)
  branch_analytic := fun x hx => (G.branch_analytic _ hx).comp (π.analyticAt x)
  equation := fun z => G.equation (pullIn π z)
  ambient := pullIn π ⁻¹' G.ambient
  ambient_open := G.ambient_open.preimage (pullIn π).continuous
  equation_analytic := fun z hz => (G.equation_analytic _ hz).comp ((pullIn π).analyticAt z)
  tied := fun x hx => by
    refine ⟨?_, ?_⟩
    · show pullIn π (Fin.append x (G.branch (π x))) ∈ G.ambient
      rw [pullIn_append]
      exact (G.tied _ hx).1
    · show G.equation (pullIn π (Fin.append x (G.branch (π x)))) = 0
      rw [pullIn_append]
      exact (G.tied _ hx).2
  regular := fun x hx => by
    have e : (fun y => G.equation (pullIn π (Fin.append x y))) =
        fun y => G.equation (Fin.append (π x) y) := funext fun y => by rw [pullIn_append]
    show Function.Bijective (fderiv ℝ (fun y => G.equation (pullIn π (Fin.append x y)))
      (G.branch (π x)))
    rw [e]
    exact G.regular _ hx
  unique := fun x hx y hy hzero => by
    have hy' : Fin.append (π x) y ∈ G.ambient := by
      have := hy; simp only [mem_preimage, pullIn_append] at this; exact this
    have hz' : G.equation (Fin.append (π x) y) = 0 := by
      have := hzero; simp only [pullIn_append] at this; exact this
    exact G.unique _ hx y hy' hz'

/-! ## Product -/

/-- The input of the first factor of a product. -/
def prodIn1 (n h1 h2 : ℕ) : Space (n + (h1 + h2)) →L[ℝ] Space (n + h1) :=
  pairL (blk1 n (h1 + h2)) ((blk1 h1 h2).comp (blk2 n (h1 + h2)))

/-- The input of the second factor of a product. -/
def prodIn2 (n h1 h2 : ℕ) : Space (n + (h1 + h2)) →L[ℝ] Space (n + h2) :=
  pairL (blk1 n (h1 + h2)) ((blk2 h1 h2).comp (blk2 n (h1 + h2)))

@[simp] theorem prodIn1_append {n h1 h2 : ℕ} (x : Space n) (y : Space h1) (w : Space h2) :
    prodIn1 n h1 h2 (Fin.append x (Fin.append y w)) = Fin.append x y := by
  simp [prodIn1]

@[simp] theorem prodIn2_append {n h1 h2 : ℕ} (x : Space n) (y : Space h1) (w : Space h2) :
    prodIn2 n h1 h2 (Fin.append x (Fin.append y w)) = Fin.append x w := by
  simp [prodIn2]

theorem hasFDerivAt_slice {n h : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space (n + h) → E} {x : Space n} {y : Space h}
    (hF : AnalyticAt ℝ F (Fin.append x y)) :
    HasFDerivAt (fun y => F (Fin.append x y)) ((fderiv ℝ F (Fin.append x y)).comp (inR n h)) y :=
  hF.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_append_right x y)

/-- The product of two regular graphs on the same base. -/
def prod {n h1 h2 : ℕ} (G1 : RegularGraph n h1) (G2 : RegularGraph n h2) :
    RegularGraph n (h1 + h2) where
  base := G1.base ∩ G2.base
  base_open := G1.base_open.inter G2.base_open
  branch := fun x => Fin.append (G1.branch x) (G2.branch x)
  branch_analytic := fun x hx => by
    have hp : AnalyticAt ℝ (fun y => (G1.branch y, G2.branch y)) x :=
      (G1.branch_analytic x hx.1).prod (G2.branch_analytic x hx.2)
    have h := AnalyticAt.comp (g := appendL h1 h2) (f := fun y => (G1.branch y, G2.branch y))
      ((appendL h1 h2).analyticAt _) hp
    exact h.congr (Eventually.of_forall fun y => by simp)
  equation := fun z => Fin.append (G1.equation (prodIn1 n h1 h2 z))
    (G2.equation (prodIn2 n h1 h2 z))
  ambient := prodIn1 n h1 h2 ⁻¹' G1.ambient ∩ prodIn2 n h1 h2 ⁻¹' G2.ambient
  ambient_open := (G1.ambient_open.preimage (prodIn1 n h1 h2).continuous).inter
    (G2.ambient_open.preimage (prodIn2 n h1 h2).continuous)
  equation_analytic := fun z hz => by
    have hp : AnalyticAt ℝ (fun y => (G1.equation (prodIn1 n h1 h2 y),
        G2.equation (prodIn2 n h1 h2 y))) z :=
      ((G1.equation_analytic _ hz.1).comp ((prodIn1 n h1 h2).analyticAt z)).prod
        ((G2.equation_analytic _ hz.2).comp ((prodIn2 n h1 h2).analyticAt z))
    have h := AnalyticAt.comp (g := appendL h1 h2)
      (f := fun y => (G1.equation (prodIn1 n h1 h2 y), G2.equation (prodIn2 n h1 h2 y)))
      ((appendL h1 h2).analyticAt _) hp
    exact h.congr (Eventually.of_forall fun y => by simp)
  tied := fun x hx => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show prodIn1 n h1 h2 (Fin.append x (Fin.append (G1.branch x) (G2.branch x))) ∈ G1.ambient
      rw [prodIn1_append]; exact (G1.tied x hx.1).1
    · show prodIn2 n h1 h2 (Fin.append x (Fin.append (G1.branch x) (G2.branch x))) ∈ G2.ambient
      rw [prodIn2_append]; exact (G2.tied x hx.2).1
    · show Fin.append (G1.equation (prodIn1 n h1 h2 (Fin.append x
        (Fin.append (G1.branch x) (G2.branch x)))))
        (G2.equation (prodIn2 n h1 h2 (Fin.append x (Fin.append (G1.branch x) (G2.branch x))))) = 0
      rw [prodIn1_append, prodIn2_append, (G1.tied x hx.1).2, (G2.tied x hx.2).2]
      ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  regular := fun x hx => by
    set b1 := G1.branch x
    set b2 := G2.branch x
    have hd1 := hasFDerivAt_slice (G1.equation_analytic _ (G1.tied x hx.1).1)
    have hd2 := hasFDerivAt_slice (G2.equation_analytic _ (G2.tied x hx.2).1)
    set D1 := (fderiv ℝ G1.equation (Fin.append x b1)).comp (inR n h1)
    set D2 := (fderiv ℝ G2.equation (Fin.append x b2)).comp (inR n h2)
    have hD1 : D1 = fderiv ℝ (fun y => G1.equation (Fin.append x y)) b1 := hd1.fderiv.symm
    have hD2 : D2 = fderiv ℝ (fun y => G2.equation (Fin.append x y)) b2 := hd2.fderiv.symm
    have hb1 : Function.Bijective D1 := by rw [hD1]; exact G1.regular x hx.1
    have hb2 : Function.Bijective D2 := by rw [hD2]; exact G2.regular x hx.2
    have e : (fun v : Space (h1 + h2) => Fin.append
        (G1.equation (prodIn1 n h1 h2 (Fin.append x v)))
        (G2.equation (prodIn2 n h1 h2 (Fin.append x v)))) =
        fun v => appendL h1 h2 ((fun y => G1.equation (Fin.append x y)) (blk1 h1 h2 v),
          (fun y => G2.equation (Fin.append x y)) (blk2 h1 h2 v)) := by
      funext v
      rw [appendL_apply]
      conv_lhs => rw [← blk_append_eq v, prodIn1_append, prodIn2_append]
    have hF : HasFDerivAt (fun v : Space (h1 + h2) => appendL h1 h2
        ((fun y => G1.equation (Fin.append x y)) (blk1 h1 h2 v),
          (fun y => G2.equation (Fin.append x y)) (blk2 h1 h2 v)))
        ((appendL h1 h2).comp ((D1.comp (blk1 h1 h2)).prod (D2.comp (blk2 h1 h2))))
        (Fin.append b1 b2) := by
      have hc1 : HasFDerivAt (fun v : Space (h1 + h2) => G1.equation (Fin.append x (blk1 h1 h2 v)))
          (D1.comp (blk1 h1 h2)) (Fin.append b1 b2) := by
        have hd1' : HasFDerivAt (fun y => G1.equation (Fin.append x y)) D1
            (blk1 h1 h2 (Fin.append b1 b2)) := by rw [blk1_append]; exact hd1
        exact hd1'.comp (Fin.append b1 b2) (blk1 h1 h2).hasFDerivAt
      have hc2 : HasFDerivAt (fun v : Space (h1 + h2) => G2.equation (Fin.append x (blk2 h1 h2 v)))
          (D2.comp (blk2 h1 h2)) (Fin.append b1 b2) := by
        have hd2' : HasFDerivAt (fun y => G2.equation (Fin.append x y)) D2
            (blk2 h1 h2 (Fin.append b1 b2)) := by rw [blk2_append]; exact hd2
        exact hd2'.comp (Fin.append b1 b2) (blk2 h1 h2).hasFDerivAt
      exact (appendL h1 h2).hasFDerivAt.comp _ (hc1.prodMk hc2)
    show Function.Bijective (fderiv ℝ (fun v : Space (h1 + h2) => Fin.append
        (G1.equation (prodIn1 n h1 h2 (Fin.append x v)))
        (G2.equation (prodIn2 n h1 h2 (Fin.append x v)))) (Fin.append b1 b2))
    rw [e, hF.fderiv]
    apply bijective_of_injective_clm
    intro u v huv
    have huv' : Fin.append (D1 (blk1 h1 h2 u)) (D2 (blk2 h1 h2 u)) =
        Fin.append (D1 (blk1 h1 h2 v)) (D2 (blk2 h1 h2 v)) := by
      simpa using huv
    obtain ⟨e1, e2⟩ := append_injective huv'
    rw [← blk_append_eq u, ← blk_append_eq v, hb1.1 e1, hb2.1 e2]
  unique := fun x hx v hv hzero => by
    rw [← blk_append_eq v] at hv hzero ⊢
    have hv1 : Fin.append x (blk1 h1 h2 v) ∈ G1.ambient := by
      have := hv.1; simpa using this
    have hv2 : Fin.append x (blk2 h1 h2 v) ∈ G2.ambient := by
      have := hv.2; simpa using this
    have hz : G1.equation (Fin.append x (blk1 h1 h2 v)) = 0 ∧
        G2.equation (Fin.append x (blk2 h1 h2 v)) = 0 := by
      have := hzero
      simp only [prodIn1_append, prodIn2_append] at this
      exact append_eq_zero this
    rw [G1.unique x hx.1 _ hv1 hz.1, G2.unique x hx.2 _ hv2 hz.2]

end RegularGraph

#print axioms RegularGraph.pullback
#print axioms RegularGraph.prod

end Hilbert16.TerminalAnnuli
