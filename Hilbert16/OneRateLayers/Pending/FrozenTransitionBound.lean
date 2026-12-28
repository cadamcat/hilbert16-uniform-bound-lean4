import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LaterTransitionJets.SmallTaylorCoeffFreeze
import Hilbert16.OneRateLayers.Pending.MatchesFinite
/-!
# The transition of an extraction with the later arguments held fixed

The Taylor operations of the transition from band `j` to band `j + 1` differentiate only the
arguments extracted at band `j + 1`. Holding every other argument at its actual value, the
transition is bounded by the size of the value on a polydisc in the extracted arguments alone,
with the same constant for every point and every frozen value.

Source: `07-regular.tex:478–509` (Taylor expansion in the current arguments with the retained
inputs, in particular `h₀` before `σ(i)`, held at their values).
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

theorem analyticAt_freezeArgs {p : ℕ} (S : Fin p → Prop) (c : Fin p → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) : AnalyticAt ℂ (freezeArgs (n := n) S c) y := by
  classical
  have h1 : AnalyticAt ℂ (fun y : (Fin p → ℂ) × ComplexSpace n => (freezeArgs (n := n) S c y).1) y := by
    rw [analyticAt_pi_iff]
    intro t
    by_cases hS : S t
    · have hf : (fun y : (Fin p → ℂ) × ComplexSpace n => (freezeArgs (n := n) S c y).1 t) =
          fun y => ((ContinuousLinearMap.proj t : (Fin p → ℂ) →L[ℂ] ℂ).comp
            (ContinuousLinearMap.fst ℂ (Fin p → ℂ) (ComplexSpace n))) y := by
        funext y
        simp [freezeArgs, hS]
      rw [hf]
      exact ContinuousLinearMap.analyticAt _ y
    · have hf : (fun y : (Fin p → ℂ) × ComplexSpace n => (freezeArgs (n := n) S c y).1 t) =
          fun _ => c t := by
        funext y
        simp [freezeArgs, hS]
      rw [hf]
      exact analyticAt_const
  have h2 : AnalyticAt ℂ (fun y : (Fin p → ℂ) × ComplexSpace n => (freezeArgs (n := n) S c y).2) y := by
    have hf : (fun y : (Fin p → ℂ) × ComplexSpace n => (freezeArgs (n := n) S c y).2) =
        fun y => (ContinuousLinearMap.snd ℂ (Fin p → ℂ) (ComplexSpace n)) y := by
      funext y
      simp [freezeArgs]
    rw [hf]
    exact ContinuousLinearMap.analyticAt _ y
  exact h1.prod h2

theorem continuous_freezeArgs {p : ℕ} (S : Fin p → Prop) (c : Fin p → ℂ) :
    Continuous (freezeArgs (n := n) S c) :=
  continuous_iff_continuousAt.mpr fun y => (analyticAt_freezeArgs S c y).continuousAt

/-- The presentation with the same arguments and factors on another open room, with the zero
value; only its arguments, factors and room enter the constant of the transition bound. -/
def FlagPresentation.onRoom (P : FlagPresentation E) (U : Set ((Fin P.count → ℂ) × ComplexSpace n))
    (hU : IsOpen U) : FlagPresentation E :=
  { P with
    room := U
    room_open := hU
    value := fun _ => 0
    analytic := fun _ _ => analyticAt_const }

/-- Freezing the arguments not extracted at band `j'` at their values at a point does not change
the extractions at bands `j ≤ j'` at that point. -/
theorem FlagPresentation.extract_freeze (P : FlagPresentation E) (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (hv : AnalyticOnNhd ℂ v P.room) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (j' : ℕ) (hjj : j ≤ j') (x : ComplexSpace (n + k)) (hx : x ∈ P.extractDomain j)
    (hfix : ∀ t, ¬ P.Early j' t → (P.pointAt j x).1 t = (P.pointAt j' x).1 t)
    (U : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hU : IsOpen U)
    (hw : AnalyticOnNhd ℂ (v ∘ freezeArgs (P.Early j') (P.pointAt j' x).1) U) :
    ((P.onRoom U hU).withValue (v ∘ freezeArgs (P.Early j') (P.pointAt j' x).1) hw).extract
        j hj α x = (P.withValue v hv).extract j hj α x := by
  classical
  rw [FlagPresentation.extract_eq_sum ((P.onRoom U hU).withValue
      (v ∘ freezeArgs (P.Early j') (P.pointAt j' x).1) hw) j hj α (P.matches_finite j hj α) x,
    FlagPresentation.extract_eq_sum (P.withValue v hv) j hj α (P.matches_finite j hj α) x]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hM : P.Matches j hj α β := (Set.Finite.mem_toFinset (P.matches_finite j hj α)).mp hβ
  congr 1
  change smallTaylorCoeff (v ∘ freezeArgs (P.Early j') (P.pointAt j' x).1) (P.pointAt j x) β =
    smallTaylorCoeff v (P.pointAt j x) β
  refine smallTaylorCoeff_comp_freezeArgs (P.Early j') (P.pointAt j' x).1 P.room_open hv
    hx.2 hfix β ?_
  intro t ht
  have hE : P.Early j t := by
    by_contra hne
    exact ht (hM.1 t hne)
  exact lt_of_lt_of_le hE hjj

/-- **Frozen transition bound.** For a fixed open room `U`, there is one constant such that for every
value analytic on the room and every point `x` in the extraction domains of bands `j` and `j + 1`, if
freezing the arguments not extracted at `j + 1` at their values at `x` maps `U` into the room, and the
value at the frozen points of the polydisc of radius `ρ` about the evaluation point of band `j + 1` is
bounded by `M` (those points lying in `U`), the transition is bounded by the dropped monomials as in
`FlagPresentation.extract_transition_bound`. Source: `07-regular.tex:478–509`. -/
theorem FlagPresentation.extract_transition_bound_frozen (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (α : Space j) (cut : ℝ) (U : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hU : IsOpen U) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧
      ∀ (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hv : AnalyticOnNhd ℂ v P.room)
        (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut → (∃ β, P.Matches (j + 1) hj (Fin.snoc α a) β) → a ∈ terms) →
        ∀ (x : ComplexSpace (n + k)) (M ρ W : ℝ), 0 < ρ → ρ ≤ 1 → 1 ≤ W →
          x ∈ P.extractDomain j → x ∈ P.extractDomain (j + 1) →
          (∀ y ∈ U, freezeArgs (P.Early (j + 1)) (P.pointAt (j + 1) x).1 y ∈ P.room) →
          (∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P.pointAt (j + 1) x).2 →
            (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) →
              y ∈ U ∧ ‖v (freezeArgs (P.Early (j + 1)) (P.pointAt (j + 1) x).1 y)‖ ≤ M) →
          (∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4) →
          (∀ t, ‖P.shifted (j + 1) t x‖ ≤ W) →
          ‖(P.withValue v hv).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
                (P.withValue v hv).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
            Cst * M * (W / ρ) ^ (P.matchDegree j hj.le α + P.transitionDegree j hj α cut + 1) *
              ∑ p ∈ P.droppedPairs j hj α cut (P.transitionDegree j hj α cut),
                ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
  classical
  obtain ⟨-, Cst, hCst, htrans⟩ := FlagPresentation.extract_transition_bound (P.onRoom U hU) j hj α cut
  refine ⟨Cst, hCst, ?_⟩
  intro v hv terms hterms hcover x M ρ W hρ hρ1 hW hxj hxj1 hmap hpoly hcur hsh
  set c := (P.pointAt (j + 1) x).1 with hc
  have hw : AnalyticOnNhd ℂ (v ∘ freezeArgs (P.Early (j + 1)) c) U := fun y hy =>
    (hv _ (hmap y hy)).comp (analyticAt_freezeArgs _ _ y)
  have h := htrans (v ∘ freezeArgs (P.Early (j + 1)) c) hw terms hterms hcover x M ρ W hρ hρ1 hW
    (fun y hy2 hy1 => hpoly y hy2 hy1) hcur hsh
  have hfixj : ∀ t, ¬ P.Early (j + 1) t → (P.pointAt j x).1 t = (P.pointAt (j + 1) x).1 t := by
    intro t ht
    have ht' : ¬ P.Early j t := fun h => ht (Nat.lt_succ_of_lt h)
    unfold FlagPresentation.pointAt
    simp only [ht, ht', if_false]
  have hfixj1 : ∀ t, ¬ P.Early (j + 1) t → (P.pointAt (j + 1) x).1 t = (P.pointAt (j + 1) x).1 t :=
    fun _ _ => rfl
  have e0 := P.extract_freeze v hv j hj.le α (j + 1) (Nat.le_succ j) x hxj hfixj U hU hw
  have e1 : ∀ a : ℝ, ((P.onRoom U hU).withValue (v ∘ freezeArgs (P.Early (j + 1)) c) hw).extract
      (j + 1) hj (Fin.snoc α a) x = (P.withValue v hv).extract (j + 1) hj (Fin.snoc α a) x := fun a =>
    P.extract_freeze v hv (j + 1) hj (Fin.snoc α a) (j + 1) le_rfl x hxj1 hfixj1 U hU hw
  rw [e0] at h
  simp only [e1] at h
  exact h

end Hilbert16.OneRateLayers
