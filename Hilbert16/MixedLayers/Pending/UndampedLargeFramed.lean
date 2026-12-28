import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.TerminalDescent
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagSum
/-!
# Undamped passages have no fast-damping substitutions (framed form)
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The statement of `mixed_undamped_large` (`MixedLayers/Pending/UndampedLarge.lean`)
with the chart-frame conjunct; it is vacuous in the same way. Take any recipe (all coefficients
`0`). For an undamped flag map `A` the large-clock regime gives `W/L → slopeLimit < ∞` on the
reference sequence (`A.large_clock_regime`, the `.mixed` branch, `h`), and both clocks are primary
combinations `∑ c_l Z_l + o` with `Z_l` the flag scales on the reference sequence
(`clock_identity`, `PrimaryCombination.eval`). If `reg.order = .gt`, the leading node of `W` is
strictly earlier than that of `L` (`mixedRegime`, `compare`, `leadIndex`), so `W / L → ∞`, a
contradiction; so no `A` has `mixedRegime A = reg`. -/
/-- The first nonzero index of a coefficient vector whose entry at `i` is nonzero and whose
earlier entries vanish is `i`. -/
private theorem undampedFramed_leadIndex_eq {m : ℕ} (c : Space m) (i : Fin m) (hi : c i ≠ 0)
    (hbefore : ∀ j, j < i → c j = 0) : leadIndex c = (i : WithTop (Fin m)) := by
  classical
  unfold leadIndex
  apply le_antisymm
  · exact Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · apply Finset.le_min
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact WithTop.coe_le_coe.mpr (not_lt.mp fun hlt => hj' (hbefore j hlt))

/-- A primary combination divided by the scale of a node `i` tends to its coefficient at `i`,
provided all earlier coefficients vanish. Source: `08-mixed.tex:105–111`; `02-flags.tex:17–49`. -/
private theorem undampedFramed_primary_scale_limit {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} (P : PrimaryCombination D) (i : Fin m)
    (hbefore : ∀ j, j < i → P.coefficient j = 0) :
    Tendsto (fun q => P.eval (D.reference q) / D.scale (D.reference q) i) atTop
      (nhds (P.coefficient i)) := by
  have hscale_pos : ∀ q j, 0 < D.scale (D.reference q) j := by
    intro q j
    rw [← congrFun (D.reference_scale q) j]
    exact D.flag.positive q j
  have hdiv : Tendsto (fun q => D.scale (D.reference q) i) atTop atTop := by
    have heq : (fun q => D.scale (D.reference q) i) = fun q => D.flag.scale q i := by
      funext q
      exact (congrFun (D.reference_scale q) i).symm
    rw [heq]
    exact D.flag.diverges i
  have hratio : ∀ j, i < j →
      Tendsto (fun q => D.scale (D.reference q) j / D.scale (D.reference q) i) atTop (nhds 0) := by
    intro j hij
    have heq : (fun q => D.scale (D.reference q) j / D.scale (D.reference q) i) =
        fun q => D.flag.scale q j / D.flag.scale q i := by
      funext q
      rw [← congrFun (D.reference_scale q) j, ← congrFun (D.reference_scale q) i]
    rw [heq]
    exact D.flag.hierarchy i j hij
  have hterm : ∀ j : Fin m,
      Tendsto (fun q => P.coefficient j * D.scale (D.reference q) j / D.scale (D.reference q) i)
        atTop (nhds (if j = i then P.coefficient i else 0)) := by
    intro j
    rcases lt_trichotomy j i with hji | hji | hij
    · simpa [hbefore j hji, ne_of_lt hji] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
    · subst j
      have heq : (fun q => P.coefficient i * D.scale (D.reference q) i /
          D.scale (D.reference q) i) = fun _ : ℕ => P.coefficient i := by
        funext q
        exact mul_div_cancel_right₀ (P.coefficient i) (ne_of_gt (hscale_pos q i))
      simpa [heq] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => P.coefficient i) atTop (nhds (P.coefficient i)))
    · simpa [ne_of_gt hij, mul_div_assoc] using (hratio j hij).const_mul (P.coefficient j)
  have hsum : Tendsto (fun q => ∑ j, P.coefficient j * D.scale (D.reference q) j /
      D.scale (D.reference q) i) atTop (nhds (∑ j, if j = i then P.coefficient i else 0)) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hprimary : Tendsto
      (fun q => (∑ j, P.coefficient j * D.scale (D.reference q) j) / D.scale (D.reference q) i)
      atTop (nhds (P.coefficient i)) := by
    have heq : (fun q => (∑ j, P.coefficient j * D.scale (D.reference q) j) /
          D.scale (D.reference q) i) =
        fun q => ∑ j, P.coefficient j * D.scale (D.reference q) j / D.scale (D.reference q) i := by
      funext q
      calc
        _ = (∑ j, P.coefficient j * D.scale (D.reference q) j) *
            (D.scale (D.reference q) i)⁻¹ := by rw [div_eq_mul_inv]
        _ = ∑ j, (P.coefficient j * D.scale (D.reference q) j) *
            (D.scale (D.reference q) i)⁻¹ := by rw [Finset.sum_mul]
        _ = _ := by simp only [div_eq_mul_inv]
    rw [heq]
    simpa using hsum
  have hordinary_bound : ∀ᶠ q in atTop,
      |P.ordinary.value (fun j => D.reference q (Fin.castAdd k j))| ≤ P.ordinary.bound :=
    Filter.Eventually.of_forall fun q =>
      P.ordinary.bounded _ (D.reference_ordinary q)
  have hordinary : Tendsto
      (fun q => P.ordinary.value (fun j => D.reference q (Fin.castAdd k j)) /
        D.scale (D.reference q) i)
      atTop (nhds 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (hordinary_bound.mono fun q hq => (abs_le.mp hq).1)
      (hordinary_bound.mono fun q hq => (abs_le.mp hq).2)
      hdiv
  have heval : (fun q => P.eval (D.reference q) / D.scale (D.reference q) i) =
      fun q =>
        (∑ j, P.coefficient j * D.scale (D.reference q) j) /
            D.scale (D.reference q) i +
          P.ordinary.value (fun j => D.reference q (Fin.castAdd k j)) /
            D.scale (D.reference q) i := by
    funext q
    simp [PrimaryCombination.eval, add_div]
  rw [heval]
  simpa using hprimary.add hordinary

/-- A primary clock expression is a retained primary combination. -/
private theorem undampedFramed_clock_index {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {primary : Fin r → PrimaryCombination C}
    (e : ClockExpression C r primary) (he : e.IsPrimary) : ∃ i, e = .primary i := by
  cases e with
  | primary i => exact ⟨i, rfl⟩
  | ordinary v => exact False.elim he

/-- In an undamped mixed passage the second clock is never led by a strictly earlier node than the
first clock: its ratio to the first clock tends to a finite limit, while a second clock led by an
earlier node would dominate the first. -/
private theorem undampedFramed_order_ne_gt {S : MixedSpec} (h : S.damped = false) {a : ℕ}
    {K : ScalarKernel a} (C : MixedCertificate K S) {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.mixed S C) D) :
    (mixedRegime A).order ≠ .gt := by
  intro hgt
  obtain ⟨hp0, hp1, hL, -, hratio, -⟩ := A.large_clock_regime
  obtain ⟨i0, h0⟩ := undampedFramed_clock_index (A.clockExpression 0) hp0
  obtain ⟨i1, h1⟩ := undampedFramed_clock_index (A.clockExpression 1) hp1
  have hcmp : compare (leadIndex (Hilbert16.OneRateLayers.clockCoefficient (A.clockExpression 0)))
      (leadIndex (Hilbert16.OneRateLayers.clockCoefficient (A.clockExpression 1))) = .gt := hgt
  have hlt : leadIndex (Hilbert16.OneRateLayers.clockCoefficient (A.clockExpression 1)) <
      leadIndex (Hilbert16.OneRateLayers.clockCoefficient (A.clockExpression 0)) :=
    compare_gt_iff_gt.mp hcmp
  have hlt' : leadIndex (A.primary i1).coefficient < leadIndex (A.primary i0).coefficient := by
    rw [h0, h1] at hlt
    exact hlt
  obtain ⟨iL, hiL, hLbefore⟩ := (A.primary i0).positive_leading
  obtain ⟨iW, hiW, hWbefore⟩ := (A.primary i1).positive_leading
  rw [undampedFramed_leadIndex_eq _ iW hiW.ne' hWbefore,
    undampedFramed_leadIndex_eq _ iL hiL.ne' hLbefore] at hlt'
  have hWL : iW < iL := WithTop.coe_lt_coe.mp hlt'
  -- evaluation of both clocks on the reference sequence
  have hdom : ∀ q, D.reference q ∈ D.domain := fun q =>
    ⟨D.reference_ordinary q, D.reference_free q⟩
  have hid0 : ∀ q, (A.clockExpression 0).eval (D.reference q) =
      (A.primary i0).eval (D.reference q) := fun q => by rw [h0] <;> rfl
  have hid1 : ∀ q, (A.clockExpression 1).eval (D.reference q) =
      (A.primary i1).eval (D.reference q) := fun q => by rw [h1] <;> rfl
  have hL' : Tendsto (fun q => (A.primary i0).eval (D.reference q)) atTop atTop :=
    Filter.Tendsto.congr (fun q => (A.clock_identity _ (hdom q) 0).trans (hid0 q)) hL
  have hratio' : Tendsto (fun q => (A.primary i1).eval (D.reference q) /
      (A.primary i0).eval (D.reference q)) atTop (nhds S.slopeLimit) :=
    Filter.Tendsto.congr (fun q => by
      dsimp only
      rw [(A.clock_identity _ (hdom q) 1).trans (hid1 q),
        (A.clock_identity _ (hdom q) 0).trans (hid0 q)]) (hratio h)
  -- both clocks divided by the scale of the leading node of the second clock
  have hWlim := undampedFramed_primary_scale_limit (A.primary i1) iW hWbefore
  have hLlim := undampedFramed_primary_scale_limit (A.primary i0) iW
    (fun j hj => hLbefore j (hj.trans hWL))
  rw [hLbefore iW hWL] at hLlim
  have hZpos : ∀ q, 0 < D.scale (D.reference q) iW := fun q => by
    rw [← congrFun (D.reference_scale q) iW]
    exact D.flag.positive q iW
  have hev : ∀ᶠ q in atTop, (A.primary i1).eval (D.reference q) /
      (A.primary i0).eval (D.reference q) < S.slopeLimit + 1 :=
    hratio'.eventually (gt_mem_nhds (lt_add_one _))
  have hLpos : ∀ᶠ q in atTop, 0 < (A.primary i0).eval (D.reference q) :=
    hL'.eventually_gt_atTop 0
  have hle : ∀ᶠ q in atTop,
      (A.primary i1).eval (D.reference q) / D.scale (D.reference q) iW ≤
        (S.slopeLimit + 1) * ((A.primary i0).eval (D.reference q) / D.scale (D.reference q) iW) := by
    filter_upwards [hev, hLpos] with q hq hLq
    have hWle : (A.primary i1).eval (D.reference q) ≤
        (S.slopeLimit + 1) * (A.primary i0).eval (D.reference q) :=
      ((div_lt_iff₀ hLq).mp hq).le
    calc (A.primary i1).eval (D.reference q) / D.scale (D.reference q) iW
        ≤ ((S.slopeLimit + 1) * (A.primary i0).eval (D.reference q)) / D.scale (D.reference q) iW :=
          div_le_div_of_nonneg_right hWle (hZpos q).le
      _ = (S.slopeLimit + 1) * ((A.primary i0).eval (D.reference q) / D.scale (D.reference q) iW) :=
          mul_div_assoc _ _ _
  have hrhs := hLlim.const_mul (S.slopeLimit + 1)
  rw [mul_zero] at hrhs
  have hcontra := le_of_tendsto_of_tendsto hWlim hrhs hle
  have hpos : 0 < (A.primary i1).coefficient iW := hiW
  linarith

/-- An undamped mixed passage has no flag substitution whose second clock leads: the
fast-damping regime is empty, so any recipe serves, with chart frames.
Source: `08-mixed.tex:209–770,1138–1225`. -/
theorem mixed_undamped_large_framed {S : MixedSpec} (h : S.damped = false) {a : ℕ}
    {K : ScalarKernel a} (C : MixedCertificate K S) (word : List (Fin a)) (reg : MixedRegime)
    (hreg : reg.order = .gt) :
    ∃ R : MixedTerminalRecipe a, ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
      (D : RealFlagCoordinates F n b) (A : PrimitiveFlagMap (.mixed S C) D), mixedRegime A = reg →
        MixedRecipeAdmissible R A ∧ ChartFramed A word (mixedTerminalArray (fun _ => R) A) ∧
          ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = mixedTerminalArray (fun _ => R) A := by
  refine ⟨⟨fun _ _ _ _ _ => 0, fun _ _ => ⟨0, 0, 0, 0, 0, 0⟩⟩, fun m n k F b D A hA => ?_⟩
  have hord : (mixedRegime A).order = .gt := by
    rw [hA]
    exact hreg
  exact absurd hord (undampedFramed_order_ne_gt h C A)

end Hilbert16.MixedLayers
