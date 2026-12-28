import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.Retest.FlagInsertion
/-!
# Retests preserve the ratio data of a mixed substitution
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/-- The minimum of a finset is sent to the minimum of its image by an order embedding. -/
private theorem min_image_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (s : Finset α) :
    (s.image (⇑f)).min = WithTop.map (⇑f) s.min := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [← Finset.coe_min' hs, WithTop.map_coe,
      Monotone.map_finset_min' f.monotone hs, Finset.coe_min']

/-- `compare` is unchanged by `WithTop.map` of an order embedding. -/
private theorem compare_withTop_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (a b : WithTop α) :
    compare (WithTop.map (⇑f) a) (WithTop.map (⇑f) b) = compare a b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe b =>
      rw [show compare (WithTop.map (⇑f) (⊤ : WithTop α)) (WithTop.map (⇑f) (↑b)) = .gt from
            compare_gt_iff_gt.2 (WithTop.coe_lt_top (f b)),
          show compare (⊤ : WithTop α) (↑b) = .gt from compare_gt_iff_gt.2 (WithTop.coe_lt_top b)]
  | coe a =>
    cases b with
    | top =>
      rw [show compare (WithTop.map (⇑f) (↑a)) (WithTop.map (⇑f) (⊤ : WithTop α)) = .lt from
            compare_lt_iff_lt.2 (WithTop.coe_lt_top (f a)),
          show compare (↑a : WithTop α) ⊤ = .lt from compare_lt_iff_lt.2 (WithTop.coe_lt_top a)]
    | coe b =>
      rw [WithTop.map_coe, WithTop.map_coe]
      rcases lt_trichotomy a b with hab | hab | hab
      · rw [compare_lt_iff_lt.2 (WithTop.coe_lt_coe.2 hab),
          compare_lt_iff_lt.2 (WithTop.coe_lt_coe.2 (f.lt_iff_lt.2 hab))]
      · rw [hab, compare_eq_iff_eq.2 rfl, compare_eq_iff_eq.2 rfl]
      · rw [compare_gt_iff_gt.2 (WithTop.coe_lt_coe.2 hab),
          compare_gt_iff_gt.2 (WithTop.coe_lt_coe.2 (f.lt_iff_lt.2 hab))]

/- Proof sketch. Write `ι c = exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))`. For each `j`, with `r, r'` from `h j`, `h' j`: `clockCoefficient (A'.clockExpression j) = ι (clockCoefficient (A.clockExpression j))` (`rw [hr, hr']`, `clockCoefficient`, `(retest_primary_clock R j hr hr').1`). Properties of `ι` from `R.exponent_coordinates` (`ι c (R.oldNode i) = c i`) and `R.exponent_zero_elsewhere` (zero off the range of `R.oldNode`): it is ℝ-linear (`ι (s • c) = s • ι c`, coordinatewise) and injective; the filter set `{i' | ι c i' ≠ 0}` is the image of `{i | c i ≠ 0}` under `R.oldNode`, so `leadIndex (ι c) = (leadIndex c).map R.oldNode` (`Finset.min` of an image under a strictly monotone map, `R.oldNode.strictMono`), and `leadValue (ι c) = leadValue c`. `compare` of `WithTop.map` of an order embedding equals `compare` of the arguments. For `proportional`: `ι w = s • ι l ↔ w = s • l` by linearity and injectivity; `decide_eq_decide`. Conclude with `MixedRegime.mk.injEq` / `cases`. -/
/-- A retest keeps the leading-node comparison, the leading coefficients and the
proportionality of the two clock vectors. Source: `08-mixed.tex:1395–1408`;
`05-elimination.tex:100–182`. -/
theorem retest_mixedRegime {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (h : ∀ j, ∃ r, A.clockExpression j = .primary r)
    (h' : ∀ j, ∃ r, A'.clockExpression j = .primary r) :
    mixedRegime A' = mixedRegime A := by
  classical
  let ι : Space m → Space m' :=
    fun c => exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))
  have hcoord : ∀ (c : Space m) (i : Fin m), ι c (R.oldNode i) = c i :=
    fun c i => R.exponent_coordinates c i
  have hzero : ∀ (c : Space m) (j : Fin m'), j ∉ Set.range (⇑R.oldNode) → ι c j = 0 :=
    fun c j hj => R.exponent_zero_elsewhere c j hj
  have hclock : ∀ j, clockCoefficient (A'.clockExpression j) =
      ι (clockCoefficient (A.clockExpression j)) := by
    intro j
    obtain ⟨r, hr⟩ := h j
    obtain ⟨r', hr'⟩ := h' j
    have hc := (retest_primary_clock R j hr hr').1
    rw [hr, hr']
    exact hc
  have hlin : ∀ (s : ℝ) (c : Space m), ι (s • c) = s • ι c := by
    intro s c
    funext j
    by_cases hj : j ∈ Set.range (⇑R.oldNode)
    · obtain ⟨i, rfl⟩ := Set.mem_range.mp hj
      rw [hcoord (s • c) i, Pi.smul_apply, Pi.smul_apply, hcoord c i]
    · rw [hzero (s • c) j hj, Pi.smul_apply, hzero c j hj, smul_zero]
  have hinj : Function.Injective ι := by
    intro c d hcd
    funext i
    rw [← hcoord c i, ← hcoord d i, hcd]
  have hidx : ∀ c : Space m, leadIndex (ι c) =
      WithTop.map (⇑R.oldNode) (leadIndex c) := by
    intro c
    have hlead {k : ℕ} (v : Space k) :
        leadIndex v = (Finset.univ.filter fun i => v i ≠ 0).min := by
      classical
      unfold leadIndex
      rfl
    rw [hlead (ι c), hlead c]
    have hfilter : (Finset.univ.filter fun j : Fin m' => ι c j ≠ 0) =
        (Finset.univ.filter fun i : Fin m => c i ≠ 0).image (⇑R.oldNode) := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter] at hj
        have hj0 : ι c j ≠ 0 := hj.2
        have hr : j ∈ Set.range (⇑R.oldNode) := by
          by_contra hnr
          exact hj0 (hzero c j hnr)
        obtain ⟨i, rfl⟩ := Set.mem_range.mp hr
        rw [hcoord c i] at hj0
        exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0⟩, rfl⟩
      · intro hj
        rw [Finset.mem_image] at hj
        obtain ⟨i, hi, rfl⟩ := hj
        rw [Finset.mem_filter] at hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hcoord c i]; exact hi.2⟩
    rw [hfilter]
    exact min_image_orderEmbedding R.oldNode _
  have hval : ∀ c : Space m, leadValue (ι c) = leadValue c := by
    intro c
    unfold leadValue
    rw [hidx c]
    cases leadIndex c with
    | top => rfl
    | coe i => exact hcoord c i
  unfold mixedRegime
  rw [MixedRegime.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hclock 0, hclock 1, hidx, hidx]
    exact compare_withTop_map R.oldNode _ _
  · funext j
    rw [hclock j, hval]
  · rw [hclock 0, hclock 1, hval, hval]
    apply decide_eq_decide.mpr
    rw [← hlin]
    exact hinj.eq_iff

end Hilbert16.MixedLayers
