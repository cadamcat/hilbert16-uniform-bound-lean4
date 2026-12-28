import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TransitionExplicit
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # The first-index transition bound with perturbations of the early arguments only -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A continuous linear map on the product of the small-argument coordinates and the ordinary
coordinates that keeps the coordinates selected by `q` and sets the others to zero. -/
private theorem frozen_linear_exists {p : ℕ} (q : Fin p → Prop) [DecidablePred q] :
    ∃ L : ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ((Fin p → ℂ) × ComplexSpace n),
      ∀ z, L z = (fun t => if q t then z.1 t else 0, z.2) := by
  let D : (Fin p → ℂ) →L[ℂ] (Fin p → ℂ) :=
    ContinuousLinearMap.pi fun t =>
      if q t then (ContinuousLinearMap.proj t : (Fin p → ℂ) →L[ℂ] ℂ) else 0
  refine ⟨ContinuousLinearMap.prodMap D (ContinuousLinearMap.id ℂ (ComplexSpace n)), fun z => ?_⟩
  refine Prod.ext (funext fun t => ?_) rfl
  by_cases h : q t <;> simp [D, h]

/-- The linear map of `frozen_linear_exists` fixes the unit vector in a selected small-argument
direction. -/
private theorem frozen_basis {p : ℕ} {q : Fin p → Prop} [DecidablePred q]
    {L : ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ((Fin p → ℂ) × ComplexSpace n)}
    (hL : ∀ z, L z = (fun t => if q t then z.1 t else 0, z.2)) {t : Fin p} (ht : q t) :
    L (Pi.single t 1, (0 : ComplexSpace n)) = (Pi.single t 1, 0) := by
  rw [hL]
  refine Prod.ext (funext fun s => ?_) rfl
  by_cases hs : s = t
  · subst hs
    simp [ht]
  · simp [hs]

/-- Iterated derivatives of a function that is analytic on an open set, composed with an affine map
`G z = L z + c` that fixes a point of the set, are unchanged in directions that `L` fixes. -/
private theorem frozen_iteratedFDeriv {p N : ℕ} {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hU : IsOpen U) {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v U)
    {L : ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ((Fin p → ℂ) × ComplexSpace n)}
    {c : (Fin p → ℂ) × ComplexSpace n}
    {G : (Fin p → ℂ) × ComplexSpace n → (Fin p → ℂ) × ComplexSpace n}
    (hG : ∀ z, G z = L z + c) {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ U) (hfix : G y = y)
    (d : Fin N → (Fin p → ℂ) × ComplexSpace n) (hd : ∀ r, L (d r) = d r) :
    iteratedFDeriv ℂ N (fun z => v (G z)) y d = iteratedFDeriv ℂ N v y d := by
  have hLy : L y + c = y := by rw [← hG y, hfix]
  set S : Set ((Fin p → ℂ) × ComplexSpace n) := (fun z => z + c) ⁻¹' U with hS
  have hSo : IsOpen S := hU.preimage (continuous_id.add continuous_const)
  have hLc : L y ∈ S := by
    show L y + c ∈ U
    rw [hLy]
    exact hy
  have hw : ContDiffOn ℂ N (fun z => v (z + c)) S :=
    (hv.contDiffOn hU.uniqueDiffOn).comp (contDiff_id.add contDiff_const).contDiffOn
      (fun z hz => hz)
  have e1 := L.iteratedFDerivWithin_comp_right hw hSo.uniqueDiffOn
    (hSo.preimage L.continuous).uniqueDiffOn hLc (i := N) le_rfl
  have h1 : iteratedFDerivWithin ℂ N ((fun z => v (z + c)) ∘ L) (L ⁻¹' S) y =
      iteratedFDeriv ℂ N ((fun z => v (z + c)) ∘ L) y :=
    iteratedFDerivWithin_of_isOpen N (hSo.preimage L.continuous) (show y ∈ L ⁻¹' S from hLc)
  have h2 : iteratedFDerivWithin ℂ N (fun z => v (z + c)) S (L y) =
      iteratedFDeriv ℂ N (fun z => v (z + c)) (L y) :=
    iteratedFDerivWithin_of_isOpen N hSo hLc
  rw [h1, h2] at e1
  have hfun : (fun z => v (G z)) = (fun z => v (z + c)) ∘ L := funext fun z => by
    simp only [Function.comp_apply, hG]
  rw [hfun, e1, iteratedFDeriv_comp_add_right (𝕜 := ℂ) (f := v) N c (L y), hLy,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext r
  exact hd r

/-- The Taylor coefficient of a frozen function, at a fixed point and for a multi-index whose
directions are fixed by the frozen linear part, equals the Taylor coefficient of the original. -/
private theorem frozen_smallTaylorCoeff {p : ℕ} {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hU : IsOpen U) {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v U)
    {L : ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ((Fin p → ℂ) × ComplexSpace n)}
    {c : (Fin p → ℂ) × ComplexSpace n}
    {G : (Fin p → ℂ) × ComplexSpace n → (Fin p → ℂ) × ComplexSpace n}
    (hG : ∀ z, G z = L z + c) {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ U) (hfix : G y = y)
    (β : Fin p → ℕ)
    (hβ : ∀ t ∈ multiIndexList β, L (Pi.single t 1, (0 : ComplexSpace n)) = (Pi.single t 1, 0)) :
    smallTaylorCoeff (fun z => v (G z)) y β = smallTaylorCoeff v y β := by
  unfold smallTaylorCoeff
  congr 1
  exact frozen_iteratedFDeriv hU hv hG hy hfix
    (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n)))
    (fun r => hβ _ (List.get_mem _ r))

/-- An index of a multi-index list has a nonzero multiplicity. -/
private theorem frozen_ne_zero_of_mem {p : ℕ} {β : Fin p → ℕ} {t : Fin p}
    (h : t ∈ multiIndexList β) : β t ≠ 0 := by
  unfold multiIndexList at h
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact hs

/-- Early arguments at band `j` are early at band `j + 1`. -/
private theorem frozen_early_succ {E : FlagChartExtension D} (P : FlagPresentation E) {j : ℕ}
    {t : Fin P.count} (h : P.Early j t) : P.Early (j + 1) t := by
  unfold FlagPresentation.Early at h ⊢
  omega

/-- The point of evaluation at band `j` has zero early coordinates. -/
private theorem frozen_pointAt_early {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ)
    (x : ComplexSpace (n + k)) {t : Fin P.count} (h : P.Early j t) :
    (P.pointAt j x).1 t = 0 := by
  simp [FlagPresentation.pointAt, h]

/-- The point of evaluation at band `j` has the actual argument in the later coordinates. -/
private theorem frozen_pointAt_not_early {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (x : ComplexSpace (n + k)) {t : Fin P.count} (h : ¬ P.Early j t) :
    (P.pointAt j x).1 t = P.argument t x := by
  simp [FlagPresentation.pointAt, h]

/-- The first-index transition bound of a flag presentation when the value is bounded only on the
perturbations of the arguments extracted at band `j + 1` (the late arguments kept at their actual values).

Proof sketch: freeze the late arguments. Let `F_x y := (fun t => if P.Early (j + 1) t then y.1 t else
(P.pointAt (j + 1) x).1 t, y.2)` (continuous, affine) and `P'' := { P with room := F_x ⁻¹' P.room, value := v ∘ F_x }`
(open room by continuity, analytic value by `hv` and composition with an affine map). `P''` has the exponents,
factors and count of `P`, so its matches, points, shifted arguments, degrees and dropped pairs are those of `P`
(`rfl`). Apply `FlagPresentation.extract_transition_bound_explicit` (`TransitionExplicit.lean`) to `P''`,
`v'' := v ∘ F_x`: its `hpoly` follows from `hpoly` here (`F_x y` keeps the late slots of the point and moves the early ones
by `≤ ρ`), `harg`, `hshift` are unchanged. The two extractions at `x` agree for `P''` and `P` (bands `j` and
`j + 1`): they are sums over the matched `β` (`FlagPresentation.extract_eq_sum`, `Pending/ExtractSum.lean`), which are
supported on the arguments early at `j + 1` (`Matches`, first clause, and `Early j ⇒ Early (j + 1)`); at both points
`F_x (P.pointAt i x) = P.pointAt i x` (late slots at `i ≤ j + 1` are the actual arguments), and the linear part of `F_x`
fixes the directions `(Pi.single t 1, 0)` with `t` early, so `smallTaylorCoeff (v ∘ F_x) (P.pointAt i x) β =
smallTaylorCoeff v (P.pointAt i x) β` (`iteratedFDeriv` of a composition with an affine map,
`ContinuousLinearMap.iteratedFDeriv_comp_right` after translating; `v` smooth near the point by `hv`).
Source: `07-regular.tex:478–509`. -/
theorem FlagPresentation.extract_transition_bound_early {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (α : Space j) (cut : ℝ) (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hv : AnalyticOnNhd ℂ v P.room)
    (terms : Finset ℝ) (hterms : ∀ a ∈ terms, a < cut)
    (hcover : ∀ a, a < cut → (∃ β, P.Matches (j + 1) hj (Fin.snoc α a) β) → a ∈ terms)
    (x : ComplexSpace (n + k)) (M ρ W : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1) (hW : 1 ≤ W)
    (hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P.pointAt (j + 1) x).2 →
      (∀ t, P.Early (j + 1) t → ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) →
      (∀ t, ¬ P.Early (j + 1) t → y.1 t = (P.pointAt (j + 1) x).1 t) → y ∈ P.room ∧ ‖v y‖ ≤ M)
    (harg : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4)
    (hshift : ∀ t, ‖P.shifted (j + 1) t x‖ ≤ W) :
    ‖(P.withValue v hv).extract j hj.le α x -
        ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
          (P.withValue v hv).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
      (1 + (4 / 3 : ℝ) ^ P.count) * M * (W / ρ) ^ (P.matchDegree j hj.le α + P.transitionDegree j hj α cut + 1) *
        ∑ p ∈ P.droppedPairs j hj α cut (P.transitionDegree j hj α cut),
          ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
  classical
  obtain ⟨L, hL⟩ := frozen_linear_exists (n := n) (fun t => P.Early (j + 1) t)
  obtain ⟨c, hc⟩ : ∃ c : (Fin P.count → ℂ) × ComplexSpace n,
      c = (fun t => if P.Early (j + 1) t then 0 else (P.pointAt (j + 1) x).1 t, 0) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : (Fin P.count → ℂ) × ComplexSpace n → (Fin P.count → ℂ) × ComplexSpace n,
      ∀ y, G y = (fun t => if P.Early (j + 1) t then y.1 t else (P.pointAt (j + 1) x).1 t, y.2) :=
    ⟨fun y => (fun t => if P.Early (j + 1) t then y.1 t else (P.pointAt (j + 1) x).1 t, y.2),
      fun y => rfl⟩
  have hG : ∀ z, G z = L z + c := by
    intro z
    rw [hGdef, hL, hc, Prod.mk_add_mk, add_zero]
    congr 1
    funext t
    by_cases h : P.Early (j + 1) t <;> simp [h]
  have hGfun : G = fun z => L z + c := funext hG
  have hGcont : Continuous G := by
    rw [hGfun]
    exact L.continuous.add continuous_const
  have hGan : ∀ z, AnalyticAt ℂ G z := by
    intro z
    rw [hGfun]
    exact (L.analyticAt z).add analyticAt_const
  have hvG : AnalyticOnNhd ℂ (v ∘ G) (G ⁻¹' P.room) :=
    hv.comp (fun z _ => hGan z) (Set.mapsTo_preimage G P.room)
  let P2 : FlagPresentation E :=
    { P with
      room := G ⁻¹' P.room
      room_open := P.room_open.preimage hGcont
      value := v ∘ G
      analytic := hvG }
  -- the frozen point of band `j + 1` lies in the room (the hypothesis at itself)
  have hroom1 : P.pointAt (j + 1) x ∈ P.room :=
    (hpoly (P.pointAt (j + 1) x) rfl (fun t _ => by rw [sub_self, norm_zero]; exact hρ.le)
      (fun t _ => rfl)).1
  -- the point of band `j` lies in the room (the hypothesis at it, with the early coordinates
  -- at most `ρ` away and the later ones exact)
  have hroom0 : P.pointAt j x ∈ P.room := by
    refine (hpoly (P.pointAt j x) rfl ?_ ?_).1
    · intro t ht
      by_cases h0 : P.Early j t
      · rw [frozen_pointAt_early P j x h0, frozen_pointAt_early P (j + 1) x ht]
        simpa using hρ.le
      · have hcur : P.Current j t := by
          unfold FlagPresentation.Current
          unfold FlagPresentation.Early at h0 ht
          omega
        rw [frozen_pointAt_not_early P j x h0, frozen_pointAt_early P (j + 1) x ht, sub_zero]
        exact (harg t hcur).trans (by linarith)
    · intro t ht
      have h0 : ¬ P.Early j t := fun h => ht (frozen_early_succ P h)
      rw [frozen_pointAt_not_early P j x h0, frozen_pointAt_not_early P (j + 1) x ht]
  -- the frozen map fixes both points of evaluation
  have hfixj : G (P.pointAt j x) = P.pointAt j x := by
    rw [hGdef]
    refine Prod.ext (funext fun t => ?_) rfl
    by_cases h1 : P.Early (j + 1) t
    · simp [h1]
    · have h0 : ¬ P.Early j t := fun h => h1 (frozen_early_succ P h)
      simp [h1, frozen_pointAt_not_early P (j + 1) x h1, frozen_pointAt_not_early P j x h0]
  have hfixj1 : G (P.pointAt (j + 1) x) = P.pointAt (j + 1) x := by
    rw [hGdef]
    refine Prod.ext (funext fun t => ?_) rfl
    by_cases h1 : P.Early (j + 1) t <;> simp [h1]
  -- the polydisc hypothesis transfers to the frozen presentation
  have hpoly2 : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P2.pointAt (j + 1) x).2 →
      (∀ t, ‖y.1 t - (P2.pointAt (j + 1) x).1 t‖ ≤ ρ) → y ∈ P2.room ∧ ‖(v ∘ G) y‖ ≤ M := by
    intro y hy2 hy1
    have hGy : G y = (fun t => if P.Early (j + 1) t then y.1 t else (P.pointAt (j + 1) x).1 t,
        y.2) := hGdef y
    have hG1 : ∀ t, P.Early (j + 1) t → (G y).1 t = y.1 t := fun t ht => by
      rw [hGy]
      simp [ht]
    have hG2 : ∀ t, ¬ P.Early (j + 1) t → (G y).1 t = (P.pointAt (j + 1) x).1 t :=
      fun t ht => by
        rw [hGy]
        simp [ht]
    have h := hpoly (G y) (by rw [hGy]; exact hy2)
      (fun t ht => by rw [hG1 t ht]; exact hy1 t) (fun t ht => hG2 t ht)
    exact ⟨h.1, h.2⟩
  -- the extractions at both bands agree for the frozen presentation
  have key_extract : ∀ (b : ℕ) (hb : b ≤ m) (γ : Space b),
      G (P.pointAt b x) = P.pointAt b x → P.pointAt b x ∈ P.room →
      (∀ β, P.Matches b hb γ β → ∀ t ∈ multiIndexList β, P.Early (j + 1) t) →
      (P2.withValue (v ∘ G) hvG).extract b hb γ x = (P.withValue v hv).extract b hb γ x := by
    intro b hb γ hfixb hroomb hdirb
    show (∑ᶠ β : Fin P.count → ℕ, if P.Matches b hb γ β then
        smallTaylorCoeff (v ∘ G) (P.pointAt b x) β * ∏ t, P.shifted b t x ^ β t else 0) =
      ∑ᶠ β : Fin P.count → ℕ, if P.Matches b hb γ β then
        smallTaylorCoeff v (P.pointAt b x) β * ∏ t, P.shifted b t x ^ β t else 0
    refine finsum_congr fun β => ?_
    by_cases hm : P.Matches b hb γ β
    · simp only [hm, ↓reduceIte]
      congr 1
      exact frozen_smallTaylorCoeff P.room_open hv hG hroomb hfixb β
        (fun t ht => frozen_basis hL (hdirb β hm t ht))
    · simp only [hm, ↓reduceIte]
  have hdir_j : ∀ β, P.Matches j hj.le α β → ∀ t ∈ multiIndexList β, P.Early (j + 1) t := by
    intro β hm t ht
    have h0 : P.Early j t := by
      by_contra h0
      exact frozen_ne_zero_of_mem ht (hm.1 t h0)
    exact frozen_early_succ P h0
  have hdir_j1 : ∀ (a : ℝ) β, P.Matches (j + 1) hj (Fin.snoc α a) β →
      ∀ t ∈ multiIndexList β, P.Early (j + 1) t := by
    intro a β hm t ht
    by_contra h0
    exact frozen_ne_zero_of_mem ht (hm.1 t h0)
  have hA := key_extract j hj.le α hfixj hroom0 hdir_j
  have hB : ∀ a : ℝ, (P2.withValue (v ∘ G) hvG).extract (j + 1) hj (Fin.snoc α a) x =
      (P.withValue v hv).extract (j + 1) hj (Fin.snoc α a) x := fun a =>
    key_extract (j + 1) hj (Fin.snoc α a) hfixj1 hroom1 (hdir_j1 a)
  have key := FlagPresentation.extract_transition_bound_explicit P2 j hj α cut (v ∘ G) hvG terms
    hterms hcover x M ρ W hρ hρle hW hpoly2 harg hshift
  rw [hA] at key
  simp only [hB] at key
  exact key
end Hilbert16.AdditiveA
