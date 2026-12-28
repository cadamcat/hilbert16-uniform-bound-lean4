import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
/-! # Joining two regular implicit graphs over their common original inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs

/-- The joined graph preserves both independent ambient restrictions and
both full equations, with the two branch tuples appended in order.
Source: 10-terminal.tex:890–945; 11-counting.tex:704–778. -/
structure JoinedRegularGraphs {n k l : ℕ} (G : RegularGraph n k) (H : RegularGraph n l) where
  graph : RegularGraph n (k + l)
  base : graph.base = G.base ∩ H.base
  branch : ∀ x, graph.branch x = Fin.append (G.branch x) (H.branch x)
  ambient : ∀ (x : Space n) (y : Space k) (z : Space l),
    Fin.append x (Fin.append y z) ∈ graph.ambient ↔
      Fin.append x y ∈ G.ambient ∧ Fin.append x z ∈ H.ambient
  equation : ∀ (x : Space n) (y : Space k) (z : Space l),
    graph.equation (Fin.append x (Fin.append y z)) =
      Fin.append (G.equation (Fin.append x y)) (H.equation (Fin.append x z))

private def blk1 (m n : ℕ) : Space (m + n) →L[ℝ] Space m := firstBlockCLM m n
private def blk2 (m n : ℕ) : Space (m + n) →L[ℝ] Space n := lastBlockCLM m n

@[simp] private theorem blk1_append {m n : ℕ} (u : Space m) (v : Space n) :
    blk1 m n (Fin.append u v) = u := by
  funext i; simp [blk1, firstBlockCLM]

@[simp] private theorem blk2_append {m n : ℕ} (u : Space m) (v : Space n) :
    blk2 m n (Fin.append u v) = v := by
  funext i; simp [blk2, lastBlockCLM]

private theorem blk_append_eq {m n : ℕ} (y : Space (m + n)) :
    Fin.append (blk1 m n y) (blk2 m n y) = y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [blk1, blk2, firstBlockCLM, lastBlockCLM]

private def appendL (m k : ℕ) : (Space m × Space k) →L[ℝ] Space (m + k) :=
  ContinuousLinearMap.pi fun i => Fin.addCases
    (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Space m) (Space k)))
    (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Space m) (Space k))) i

@[simp] private theorem appendL_apply {m k : ℕ} (u : Space m × Space k) :
    appendL m k u = Fin.append u.1 u.2 := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [appendL]

private def inR (n h : ℕ) : Space h →L[ℝ] Space (n + h) :=
  (appendL n h).comp (ContinuousLinearMap.inr ℝ (Space n) (Space h))

@[simp] private theorem inR_apply {n h : ℕ} (y : Space h) : inR n h y = Fin.append 0 y := by
  simp [inR]

private theorem append_eq_add_inR {n h : ℕ} (x : Space n) (y : Space h) :
    Fin.append x y = Fin.append x 0 + inR n h y := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

private theorem hasFDerivAt_append_right {n h : ℕ} (x : Space n) (y : Space h) :
    HasFDerivAt (fun y : Space h => Fin.append x y) (inR n h) y := by
  have : (fun y : Space h => Fin.append x y) = fun y => Fin.append x 0 + inR n h y :=
    funext fun y => append_eq_add_inR x y
  rw [this]
  exact (inR n h).hasFDerivAt.const_add _

private def pairL {n m k : ℕ} (A : Space n →L[ℝ] Space m) (B : Space n →L[ℝ] Space k) :
    Space n →L[ℝ] Space (m + k) :=
  (appendL m k).comp (A.prod B)

@[simp] private theorem pairL_apply {n m k : ℕ} (A : Space n →L[ℝ] Space m)
    (B : Space n →L[ℝ] Space k) (z : Space n) : pairL A B z = Fin.append (A z) (B z) := by
  simp [pairL]

private theorem append_injective {m k : ℕ} {a a' : Space m} {b b' : Space k}
    (h : Fin.append a b = Fin.append a' b') : a = a' ∧ b = b' := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · have := congrFun h (Fin.castAdd k i)
    simpa using this
  · have := congrFun h (Fin.natAdd m i)
    simpa using this

private theorem append_eq_zero {m k : ℕ} {a : Space m} {b : Space k} (h : Fin.append a b = 0) :
    a = 0 ∧ b = 0 := by
  have h0 : (0 : Space (m + k)) = Fin.append (0 : Space m) (0 : Space k) := by
    ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [h0] at h
  exact append_injective h

private theorem bijective_of_injective_clm {k : ℕ} (T : Space k →L[ℝ] Space k)
    (h : Function.Injective T) : Function.Bijective T :=
  ⟨h, LinearMap.injective_iff_surjective.mp h⟩

private def prodIn1 (n h1 h2 : ℕ) : Space (n + (h1 + h2)) →L[ℝ] Space (n + h1) :=
  pairL (blk1 n (h1 + h2)) ((blk1 h1 h2).comp (blk2 n (h1 + h2)))

private def prodIn2 (n h1 h2 : ℕ) : Space (n + (h1 + h2)) →L[ℝ] Space (n + h2) :=
  pairL (blk1 n (h1 + h2)) ((blk2 h1 h2).comp (blk2 n (h1 + h2)))

@[simp] private theorem prodIn1_append {n h1 h2 : ℕ} (x : Space n) (y : Space h1) (w : Space h2) :
    prodIn1 n h1 h2 (Fin.append x (Fin.append y w)) = Fin.append x y := by
  simp [prodIn1]

@[simp] private theorem prodIn2_append {n h1 h2 : ℕ} (x : Space n) (y : Space h1) (w : Space h2) :
    prodIn2 n h1 h2 (Fin.append x (Fin.append y w)) = Fin.append x w := by
  simp [prodIn2]

private theorem hasFDerivAt_slice {n h : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space (n + h) → E} {x : Space n} {y : Space h}
    (hF : AnalyticAt ℝ F (Fin.append x y)) :
    HasFDerivAt (fun y => F (Fin.append x y)) ((fderiv ℝ F (Fin.append x y)).comp (inR n h)) y :=
  hF.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_append_right x y)

private def rgProd {n h1 h2 : ℕ} (G1 : RegularGraph n h1) (G2 : RegularGraph n h2) :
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

/- Use the two block projections from the enlarged coordinates to define
the ambient preimages and appended equations. Append the branch values.
The derivative in the new coordinates is conjugate to the product of the
two old bijective derivatives. Uniqueness follows separately in each block. -/
/-- Two supplied regular graphs have a single regular joint graph on the
intersection of their original bases, preserving all original restrictions.
No common analytic radius or estimate across a family of graph choices is
required. Source: 10-terminal.tex:890–945; 11-counting.tex:704–778. -/
theorem joint_regular_graph_pair_exists {n k l : ℕ}
    (G : RegularGraph n k) (H : RegularGraph n l) :
    Nonempty (JoinedRegularGraphs G H) := by
  refine ⟨{
    graph := rgProd G H
    base := rfl
    branch := fun _ => rfl
    ambient := ?_
    equation := ?_ }⟩
  · intro x y z
    change (prodIn1 n k l (Fin.append x (Fin.append y z)) ∈ G.ambient ∧
      prodIn2 n k l (Fin.append x (Fin.append y z)) ∈ H.ambient) ↔ _
    rw [prodIn1_append, prodIn2_append]
  · intro x y z
    change Fin.append (G.equation (prodIn1 n k l (Fin.append x (Fin.append y z))))
      (H.equation (prodIn2 n k l (Fin.append x (Fin.append y z)))) = _
    rw [prodIn1_append, prodIn2_append]

end Hilbert16.RawPackets
