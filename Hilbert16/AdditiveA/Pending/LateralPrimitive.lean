import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.LateralDecomposition
import Hilbert16.AdditiveA.Pending.StarPrimitive
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # Primitives on the standard extended polygons with analytic parameters -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Reorder `(z, w, a) ↦ ((z, a), w)` (a continuous ℂ-linear equivalence
`ℂ × ℂ × E ≃L (ℂ × E) × ℂ`), so the domain becomes `(Z ×ˢ A) ×ˢ Ω`. Take `W₀, W₁` from
`lateral_domain_decomposition` and primitives `F₀` on `W₀` vanishing at `-9R`, `F₁` on
`W₁` vanishing at `9R` from `exists_star_primitive` (with `V = Z ×ˢ A`, open). On the
convex open set `W₀ ∩ W₁` (preconnected), `F₀ p - F₁ p` has zero derivative, hence is
constant (`IsOpen.is_const_of_deriv_eq_zero` or `Convex.is_const_of_fderivWithin_eq_zero`);
with `c ∈ W₀ ∩ W₁` put `κ p := F₀ p c - F₁ p c` (analytic in `p`). For `ε = -1` set
`F p w := if w ∈ W₀ then F₀ p w else F₁ p w + κ p`; for `ε = 1` set
`F p w := if w ∈ W₁ then F₁ p w else F₀ p w - κ p`. On `W₀` (resp. `W₁`) `F` agrees with
`F₀` (resp. `F₁ + κ`, using the constancy on the overlap), both open, so `F` is analytic
and has derivative `f` locally; it vanishes at the chosen vertex. Transport back. -/
/-- On a standard extended polygon, a function analytic jointly with the inner
clock and the independent arguments has a primitive in the lateral variable,
analytic jointly, vanishing at the vertex `ε · factor · R`.
Source: `06-additive.tex:206–234`. -/
theorem exists_lateral_primitive (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {Z : Set ℂ} (hZ : IsOpen Z) {A : Set E} (hA : IsOpen A)
    {f : ℂ × ℂ × E → ℂ} (hf : AnalyticOnNhd ℂ f (Z ×ˢ (G.domain upper q R ×ˢ A))) :
    ∃ F : ℂ × ℂ × E → ℂ, AnalyticOnNhd ℂ F (Z ×ˢ (G.domain upper q R ×ˢ A)) ∧
      (∀ x ∈ Z ×ˢ (G.domain upper q R ×ˢ A),
        HasDerivAt (fun w => F (x.1, w, x.2.2)) (f x) x.2.1) ∧
      ∀ z ∈ Z, ∀ a ∈ A, F (z, ((ε * (G.factor * R) : ℝ) : ℂ), a) = 0 := by
  classical
  let Ω : Set ℂ := G.domain upper q R
  let V : Set (ℂ × E) := Z ×ˢ A
  let D : Set (ℂ × ℂ × E) := Z ×ˢ (Ω ×ˢ A)
  let e : ((ℂ × E) × ℂ) ≃L[ℂ] (ℂ × ℂ × E) :=
    (ContinuousLinearEquiv.prodAssoc ℂ ℂ E ℂ).trans
      ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr
        (ContinuousLinearEquiv.prodComm ℂ E ℂ))
  have ereorder (z : ℂ) (a : E) (w : ℂ) : e ((z, a), w) = (z, (w, a)) := by
    simp [e]
  have ereorder_symm (z w : ℂ) (a : E) : e.symm (z, (w, a)) = ((z, a), w) := by
    have h := congrArg e.symm (ereorder z a w)
    simpa using h.symm
  have hpre : e ⁻¹' D = V ×ˢ Ω := by
    ext y
    rcases y with ⟨p, w⟩
    rcases p with ⟨z, a⟩
    simp only [Set.mem_preimage, Set.mem_prod, D, V]
    rw [ereorder]
    simp only [Set.mem_prod]
    simp [and_assoc, and_left_comm, and_comm]
  have hV : IsOpen V := hZ.prod hA
  obtain ⟨W₀, W₁, hW₀, hW₁, hUnion, hleft, hstar₀, hright, hstar₁, hconv,
    hnonempty⟩ :=
      lateral_domain_decomposition G hG upper q R hq hR
  have hW₀sub : W₀ ⊆ Ω := by
    intro w hw
    change w ∈ G.domain upper q R
    rw [hUnion]
    exact Or.inl hw
  have hW₁sub : W₁ ⊆ Ω := by
    intro w hw
    change w ∈ G.domain upper q R
    rw [hUnion]
    exact Or.inr hw
  let g : (ℂ × E) → ℂ → ℂ := fun p w => f (e (p, w))
  have hfg : AnalyticOnNhd ℂ (fun y : ((ℂ × E) × ℂ) => g y.1 y.2) (V ×ˢ Ω) := by
    rw [← hpre]
    change AnalyticOnNhd ℂ (f ∘ e) (e ⁻¹' D)
    exact hf.compContinuousLinearMap (u := e.toContinuousLinearMap)
  have hfg₀ : AnalyticOnNhd ℂ (fun y : ((ℂ × E) × ℂ) => g y.1 y.2)
      (V ×ˢ W₀) := hfg.mono (Set.prod_mono Subset.rfl hW₀sub)
  have hfg₁ : AnalyticOnNhd ℂ (fun y : ((ℂ × E) × ℂ) => g y.1 y.2)
      (V ×ˢ W₁) := hfg.mono (Set.prod_mono Subset.rfl hW₁sub)
  have s₀ : ((-(G.factor * R) : ℝ) : ℂ) ∈ W₀ := hleft
  have s₁ : (((G.factor * R) : ℝ) : ℂ) ∈ W₁ := hright
  obtain ⟨P₀, hP₀, hP₀deriv, hP₀zero⟩ :=
    exists_star_primitive (E := ℂ × E) hV hW₀ s₀ hstar₀ (f := g) hfg₀
  obtain ⟨P₁, hP₁, hP₁deriv, hP₁zero⟩ :=
    exists_star_primitive (E := ℂ × E) hV hW₁ s₁ hstar₁ (f := g) hfg₁
  obtain ⟨c, hc⟩ := hnonempty
  have hIopen : IsOpen (W₀ ∩ W₁) := hW₀.inter hW₁
  have hIpre : IsPreconnected (W₀ ∩ W₁) := hconv.isPreconnected
  have hconst (p : ℂ × E) (hp : p ∈ V) {x y : ℂ}
      (hx : x ∈ W₀ ∩ W₁) (hy : y ∈ W₀ ∩ W₁) :
      P₀ p x - P₁ p x = P₀ p y - P₁ p y := by
    have hdiff : DifferentiableOn ℂ (fun w : ℂ => P₀ p w - P₁ p w) (W₀ ∩ W₁) := by
      intro w hw
      exact (hP₀deriv p hp w hw.1).differentiableAt.differentiableWithinAt.sub
        (hP₁deriv p hp w hw.2).differentiableAt.differentiableWithinAt
    have hderiv : (W₀ ∩ W₁).EqOn (deriv (fun w : ℂ => P₀ p w - P₁ p w)) 0 := by
      intro w hw
      have hd := (hP₀deriv p hp w hw.1).sub (hP₁deriv p hp w hw.2)
      change deriv (P₀ p - P₁ p) w = 0
      simpa using hd.deriv
    exact hIopen.is_const_of_deriv_eq_zero hIpre hdiff hderiv hx hy
  let κ : (ℂ × E) → ℂ := fun p => P₀ p c - P₁ p c
  have hκ : AnalyticOnNhd ℂ κ V := by
    intro p hp
    change AnalyticAt ℂ (fun p' => P₀ p' c - P₁ p' c) p
    exact (hP₀ (p, c) ⟨hp, hc.1⟩).curry_left.sub
      (hP₁ (p, c) ⟨hp, hc.2⟩).curry_left
  have hκjoint : AnalyticOnNhd ℂ (fun y : ((ℂ × E) × ℂ) => κ y.1) (V ×ˢ W₁) := by
    have hfst : AnalyticOnNhd ℂ (fun y : ((ℂ × E) × ℂ) => y.1) (V ×ˢ W₁) :=
      analyticOnNhd_fst
    have hmap : MapsTo (fun y : ((ℂ × E) × ℂ) => y.1) (V ×ˢ W₁) V :=
      fun y hy => hy.1
    have h := hκ.comp hfst hmap
    simpa [Function.comp_def] using h
  let P₁' : ((ℂ × E) × ℂ) → ℂ := fun y => P₁ y.1 y.2 + κ y.1
  have hP₁' : AnalyticOnNhd ℂ P₁' (V ×ˢ W₁) := by
    change AnalyticOnNhd ℂ (fun y => P₁ y.1 y.2 + κ y.1) (V ×ˢ W₁)
    exact hP₁.add hκjoint
  let P : (ℂ × E) → ℂ → ℂ := fun p w =>
    if w ∈ W₀ then P₀ p w else P₁ p w + κ p
  have hglueW₁ (p : ℂ × E) (hp : p ∈ V) (w : ℂ) (hw₁ : w ∈ W₁) :
      P p w = P₁ p w + κ p := by
    by_cases hw₀ : w ∈ W₀
    · have h := hconst p hp ⟨hw₀, hw₁⟩ hc
      dsimp [P]
      rw [if_pos hw₀]
      dsimp [κ] at h ⊢
      linear_combination h
    · simp [P, hw₀]
  have hPjoint : AnalyticOnNhd ℂ (fun y : ((ℂ × E) × ℂ) => P y.1 y.2)
      (V ×ˢ Ω) := by
    intro y hy
    have hyW : y.2 ∈ W₀ ∪ W₁ := by
      rw [← hUnion]
      exact hy.2
    rcases hyW with hy₀ | hy₁
    · have hlocal := hP₀ (y.1, y.2) ⟨hy.1, hy₀⟩
      apply hlocal.congr
      filter_upwards [(hV.prod hW₀).mem_nhds ⟨hy.1, hy₀⟩] with y' hy'
      simp [P, hy'.2]
    · have hlocal := hP₁' (y.1, y.2) ⟨hy.1, hy₁⟩
      apply hlocal.congr
      filter_upwards [(hV.prod hW₁).mem_nhds ⟨hy.1, hy₁⟩] with y' hy'
      change P₁' y' = P y'.1 y'.2
      simpa [P₁'] using (hglueW₁ y'.1 hy'.1 y'.2 hy'.2).symm
  have hPderiv (p : ℂ × E) (hp : p ∈ V) (w : ℂ) (hw : w ∈ Ω) :
      HasDerivAt (P p) (g p w) w := by
    have hwW : w ∈ W₀ ∨ w ∈ W₁ := by
      change w ∈ W₀ ∪ W₁
      rw [← hUnion]
      exact hw
    rcases hwW with hw₀ | hw₁
    · apply (hP₀deriv p hp w hw₀).congr_of_eventuallyEq
      filter_upwards [hW₀.mem_nhds hw₀] with t ht
      simp [P, ht]
    · apply ((hP₁deriv p hp w hw₁).add_const (κ p)).congr_of_eventuallyEq
      filter_upwards [hW₁.mem_nhds hw₁] with t ht
      exact hglueW₁ p hp t ht
  let sε : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  have hsε : sε ∈ Ω := by
    change sε ∈ G.domain upper q R
    rw [hUnion]
    rcases hε with hneg | hpos
    · have hs : sε = ((-(G.factor * R) : ℝ) : ℂ) := by simp [sε, hneg]
      rw [hs]
      exact Or.inl s₀
    · have hs : sε = (((G.factor * R) : ℝ) : ℂ) := by simp [sε, hpos]
      rw [hs]
      exact Or.inr s₁
  have hEval : AnalyticOnNhd ℂ (fun p : ℂ × E => P p sε) V := by
    intro p hp
    exact (hPjoint (p, sε) ⟨hp, hsε⟩).curry_left
  have hEvalJoint : AnalyticOnNhd ℂ (fun y : ((ℂ × E) × ℂ) => P y.1 sε)
      (V ×ˢ Ω) := by
    have hfst : AnalyticOnNhd ℂ (fun y : ((ℂ × E) × ℂ) => y.1) (V ×ˢ Ω) :=
      analyticOnNhd_fst
    have hmap : MapsTo (fun y : ((ℂ × E) × ℂ) => y.1) (V ×ˢ Ω) V :=
      fun y hy => hy.1
    have h := hEval.comp hfst hmap
    simpa [Function.comp_def] using h
  let Q : (ℂ × E) → ℂ → ℂ := fun p w => P p w - P p sε
  have hQjoint : AnalyticOnNhd ℂ (fun y : ((ℂ × E) × ℂ) => Q y.1 y.2)
      (V ×ˢ Ω) := by
    change AnalyticOnNhd ℂ (fun y => P y.1 y.2 - P y.1 sε) (V ×ˢ Ω)
    exact hPjoint.sub hEvalJoint
  have hQderiv (p : ℂ × E) (hp : p ∈ V) (w : ℂ) (hw : w ∈ Ω) :
      HasDerivAt (Q p) (g p w) w := by
    simpa [Q] using (hPderiv p hp w hw).sub_const (P p sε)
  have hQzero (p : ℂ × E) : Q p sε = 0 := by
    simp [Q]
  let F : ℂ × ℂ × E → ℂ := fun x => Q (e.symm x).1 (e.symm x).2
  have hQorig : AnalyticOnNhd ℂ F D := by
    have h := hQjoint.compContinuousLinearMap (u := e.symm.toContinuousLinearMap)
    have hs : D = e.symm ⁻¹' (V ×ˢ Ω) := by
      calc
        D = e.symm ⁻¹' (e ⁻¹' D) := by
          ext x
          simp [Set.mem_preimage]
        _ = e.symm ⁻¹' (V ×ˢ Ω) := by rw [hpre]
    rw [hs]
    simpa [F, Function.comp_def] using h
  refine ⟨F, hQorig, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨hz, hw, ha⟩
    have hp : (x.1, x.2.2) ∈ V := ⟨hz, ha⟩
    have hd := hQderiv (x.1, x.2.2) hp x.2.1 hw
    have hfun : (fun w : ℂ => F (x.1, w, x.2.2)) = Q (x.1, x.2.2) := by
      funext w
      simp [F, ereorder_symm]
    rw [hfun]
    simpa [g, ereorder] using hd
  · intro z hz a ha
    have hp : (z, a) ∈ V := ⟨hz, ha⟩
    simpa [F, sε, ereorder_symm] using hQzero (z, a)

end Hilbert16.AdditiveA
